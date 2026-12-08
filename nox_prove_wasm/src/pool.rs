// NONOS Operating System (AGPL-3.0-or-later)

//! The worker pool of the threaded build: the instances of this module in the
//! Web Workers of a page share one memory. One worker proves and registers
//! the pool (`np_set_pool`); every other worker calls `np_worker`, which
//! waits on `GEN` and takes job indices until none are left. A job is
//! published only while no worker is inside one: `run` clears `OPEN`, waits
//! for `ACTIVE` to reach 0, writes the pointer, the count and a fresh `NEXT`,
//! then sets `OPEN` and moves `GEN`. A worker raises `ACTIVE` before it reads
//! `OPEN` (all SeqCst), so either `run` sees it and waits, or it sees `OPEN`
//! clear and takes nothing.

use core::arch::wasm32::{memory_atomic_notify, memory_atomic_wait32};
use core::sync::atomic::{AtomicU32, AtomicUsize, Ordering::SeqCst};

static GEN: AtomicU32 = AtomicU32::new(0);
static NEXT: AtomicUsize = AtomicUsize::new(0);
static COUNT: AtomicUsize = AtomicUsize::new(0);
static DONE: AtomicU32 = AtomicU32::new(0);
static ACTIVE: AtomicU32 = AtomicU32::new(0);
static OPEN: AtomicU32 = AtomicU32::new(0);
static JOB: [AtomicUsize; 2] = [AtomicUsize::new(0), AtomicUsize::new(0)];

fn wait(a: &AtomicU32, seen: u32) {
    // SAFETY: `a` is a live, aligned 32-bit atomic in shared memory; the
    // wait returns at once if it no longer holds `seen`.
    unsafe { memory_atomic_wait32(a.as_ptr().cast(), seen as i32, -1) };
}

fn wake(a: &AtomicU32) {
    // SAFETY: `a` is a live, aligned 32-bit atomic in shared memory.
    unsafe { memory_atomic_notify(a.as_ptr().cast(), u32::MAX) };
}

/// Takes indices of the published job until none are left. The pointer and
/// the count are read after the index, so an index of the current job always
/// meets that job.
fn work() {
    loop {
        let i = NEXT.fetch_add(1, SeqCst);
        if i >= COUNT.load(SeqCst) {
            return;
        }
        let parts = [JOB[0].load(SeqCst), JOB[1].load(SeqCst)];
        // SAFETY: `parts` is the fat pointer `run` stored for the job whose
        // index `i` is: fields are written only while no worker is inside
        // `work`, and `run` returns, ending the job, only after every index
        // below the count has finished (DONE).
        let job = unsafe { core::mem::transmute::<[usize; 2], &(dyn Fn(usize) + Sync)>(parts) };
        job(i);
        DONE.fetch_add(1, SeqCst);
        wake(&DONE);
    }
}

/// `job(0), ..., job(t - 1)` on this thread and the waiting workers.
fn run(t: usize, job: &(dyn Fn(usize) + Sync)) {
    OPEN.store(0, SeqCst);
    loop {
        let a = ACTIVE.load(SeqCst);
        if a == 0 {
            break;
        }
        wait(&ACTIVE, a);
    }
    // SAFETY: a fat pointer is two words; it is read back only while `job`
    // is alive (see `work`).
    let parts = unsafe { core::mem::transmute::<&(dyn Fn(usize) + Sync), [usize; 2]>(job) };
    JOB[0].store(parts[0], SeqCst);
    JOB[1].store(parts[1], SeqCst);
    COUNT.store(t, SeqCst);
    DONE.store(0, SeqCst);
    NEXT.store(0, SeqCst);
    OPEN.store(1, SeqCst);
    GEN.fetch_add(1, SeqCst);
    wake(&GEN);
    work();
    loop {
        let d = DONE.load(SeqCst);
        if d as usize >= t {
            break;
        }
        wait(&DONE, d);
    }
}

/// Registers the pool of `threads` threads (this one and the workers) with
/// the prover; 0 if one was already registered.
#[no_mangle]
pub extern "C" fn np_set_pool(threads: usize) -> u32 {
    stark8::par::set_pool(threads, run) as u32
}

/// A worker: never returns. Call it after this instance has its own stack
/// and thread-local block.
#[no_mangle]
pub extern "C" fn np_worker() {
    let mut seen = GEN.load(SeqCst);
    loop {
        wait(&GEN, seen);
        seen = GEN.load(SeqCst);
        ACTIVE.fetch_add(1, SeqCst);
        if OPEN.load(SeqCst) == 1 {
            work();
        }
        ACTIVE.fetch_sub(1, SeqCst);
        wake(&ACTIVE);
    }
}
