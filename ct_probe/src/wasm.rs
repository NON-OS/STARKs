// NONOS Operating System (AGPL-3.0-or-later)

//! Exports for `ci/ct_wasm.py`, which runs the wasm build under wasmtime
//! with fuel metering: the host takes a buffer (`ct_input`), writes an
//! NPW1 transfer into it, and reads the fuel each export burns. A fresh
//! instance for every input keeps the allocator alike.

use alloc::vec::Vec;
use core::alloc::{GlobalAlloc, Layout};

/// A bump allocator over memory the host reserves before it measures, so
/// every export runs the same allocator steps whatever the heap holds:
/// dlmalloc branches on the free lists a public setup leaves.
struct Bump;

static mut NEXT: usize = 0;

// SAFETY: wasm runs one thread; NEXT only grows, and every block handed
// out lies below the memory the host reserved with `ct_reserve`.
unsafe impl GlobalAlloc for Bump {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        // SAFETY: one thread, as above.
        unsafe {
            let at = (NEXT + l.align() - 1) & !(l.align() - 1);
            NEXT = at + l.size();
            at as *mut u8
        }
    }
    unsafe fn dealloc(&self, _: *mut u8, _: Layout) {}
}

#[global_allocator]
static ALLOC: Bump = Bump;

/// Reserves `pages` of 64 KiB for the allocator, past the memory in use.
#[no_mangle]
pub extern "C" fn ct_reserve(pages: usize) -> usize {
    let start = core::arch::wasm32::memory_grow(0, pages);
    // SAFETY: one thread, before any allocation.
    unsafe { NEXT = start * 65536 };
    start
}

static mut INPUT: Vec<u8> = Vec::new();

/// A buffer of `len` bytes for the host to write the input into.
#[no_mangle]
pub extern "C" fn ct_input(len: usize) -> *mut u8 {
    // SAFETY: wasm runs one thread, and the host calls the exports one at
    // a time, so no other reference to INPUT is alive here.
    unsafe {
        INPUT = alloc::vec![0; len];
        (*core::ptr::addr_of_mut!(INPUT)).as_mut_ptr()
    }
}

fn input() -> &'static [u8] {
    // SAFETY: as in `ct_input`; the host has finished writing the buffer.
    unsafe { (*core::ptr::addr_of!(INPUT)).as_slice() }
}

/// Ops 1, 2 and 3 of the device API on the input: the bytes of the replies.
#[no_mangle]
pub extern "C" fn ct_ops() -> usize {
    let npw = input();
    (1..=3u16)
        .map(|op| shield_kit::handle(&mut shield_kit::request(op, npw)).len())
        .sum()
}

/// The trace fill of the input: its first value.
#[no_mangle]
pub extern "C" fn ct_fill() -> u64 {
    let t = air8::shield::input::parse(input()).expect("NPW1");
    air8::shield::trace::trace(&t.w)[0][0].value()
}

static mut PREPARED: Option<crate::stages::Prepared> = None;

/// The input made ready for the stages: its AIR, built from the public
/// words, the domains, the trace and the entropy. Not measured.
#[no_mangle]
pub extern "C" fn ct_prepare() {
    let p = crate::stages::prepare(input());
    // SAFETY: as in `ct_input`.
    unsafe { PREPARED = Some(p) };
}

/// The prover on the prepared input to the composition tree: a byte of
/// the root.
#[no_mangle]
pub extern "C" fn ct_stages() -> u8 {
    // SAFETY: as in `ct_input`; `ct_prepare` ran first.
    let p = unsafe { (*core::ptr::addr_of!(PREPARED)).as_ref() }.expect("ct_prepare first");
    crate::stages::run(p)[0]
}
