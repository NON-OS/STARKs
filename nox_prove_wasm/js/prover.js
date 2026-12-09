// NONOS Operating System (AGPL-3.0-or-later)
//
// The page side of the prover: the module runs in a dedicated Worker
// (prover-worker.js), never on the page thread, so the page stays
// responsive for the whole proof.
//
//   const p = new Prover(wasmBytes, workerUrl, (stage, info) => show(stage),
//                        { threaded: threadedBytes, helper: "worker.js" });
//   const proof = await p.proveWitness(npw);    // Uint8Array
//   p.cancel();                                 // rejects with "cancelled"
//
// The threaded build is used only when it is given and the page is
// cross-origin isolated with SharedArrayBuffer present; otherwise the one
// thread build runs, which needs no headers. `p.threads` says which ran.
// Stages: loading, ready, proving, phase (with `percent`, as each of the
// six phases of the prover ends), then done, refused or cancelled.
// cancel() rejects the running proof at once, so the page shows it
// cancelled. On an isolated page it also sets a shared flag the Worker
// reads as each phase ends: the prover stops there with every buffer
// cleared, the stage "cleared" follows and the Worker stays. If that has
// not happened within `opts.grace` ms (GRACE by default) the Worker is
// terminated (stage "terminated"). Without isolation there is no flag a
// running Worker can read, so cancel() terminates it at once; its module
// memory is then freed by the browser with no wipe. A new proof waits until
// the old one is cleared or its Worker gone, so two prover heaps (about
// 200 MB each) never coexist.

/// Percent of the proof done as phase 1 to 6 ends: the wall time shares of
/// the phases, measured on the wasm prover (PHONE.md).
const DONE = [29, 35, 53, 72, 99, 100];

/// 1.5 times the longest phase at the 4x phone emulation: trace, 29.3% of
/// the 24.26 s t1 median (PHONE.md), 7.1 s.
const GRACE = 10700;

export class Prover {
  constructor(wasm, url, onStage = () => {}, opts = {}) {
    this.wasm = wasm;
    this.opts = opts;
    this.threads = 0;
    this.url = url;
    this.onStage = onStage;
    this.worker = null;
    this.pending = null;
    this.flag = null;
    this.stopping = null;
  }

  start() {
    if (this.worker) return this.ready;
    this.onStage("loading");
    this.worker = new Worker(this.url);
    this.ready = new Promise((ok, fail) => {
      this.worker.onerror = (e) => fail(new Error(e.message));
      this.worker.onmessage = ({ data }) => {
        if (data.stage === "phase") {
          if (this.pending) this.onStage("phase", { phase: data.phase, percent: DONE[data.phase - 1] });
          return;
        }
        if (this.stopping && data.stage === "refused") {
          clearTimeout(this.stopping);
          this.stopping = null;
          Atomics.store(this.flag, 0, 0);
          this.onStage("cleared");
          return this.goneOk();
        }
        this.onStage(data.stage, data);
        if (data.stage === "ready") {
          this.threads = data.threads;
          return ok();
        }
        if (!this.pending) return;
        const { ok: done, fail: no } = this.pending;
        if (data.stage === "done") this.settle(() => done(new Uint8Array(data.proof)));
        if (data.stage === "refused") this.settle(() => no(Object.assign(new Error("refused"), { code: data.code })));
      };
    });
    const { threaded, helper } = this.opts;
    const iso = globalThis.crossOriginIsolated === true && typeof SharedArrayBuffer === "function";
    const flag = iso ? new SharedArrayBuffer(4) : undefined;
    this.flag = flag ? new Int32Array(flag) : null;
    if (threaded && iso) {
      const threads = Math.max(2, Math.min(this.opts.threads ?? navigator.hardwareConcurrency ?? 4, 8));
      this.worker.postMessage({ init: threaded, flag, threads, helper: new URL(helper, location.href).href });
    } else this.worker.postMessage({ init: this.wasm, flag });
    return this.ready;
  }

  settle(f) {
    this.pending = null;
    f();
  }

  async run(msg, transfer = []) {
    if (this.pending) throw new Error("a proof is already running");
    if (this.stopping) await this.gone;
    await this.start();
    return new Promise((ok, fail) => {
      this.pending = { ok, fail };
      this.worker.postMessage(msg, transfer);
    });
  }

  proveExample() {
    return this.run({ prove: "example" });
  }

  /// npw and entropy are copied to the Worker and zeroed here; without
  /// entropy the Worker draws 32 fresh bytes itself.
  proveWitness(npw, entropy) {
    const n = new Uint8Array(npw).slice();
    npw.fill?.(0);
    const msg = { prove: "witness", npw: n.buffer };
    const transfer = [n.buffer];
    if (entropy) {
      const e = new Uint8Array(entropy).slice();
      entropy.fill?.(0);
      msg.entropy = e.buffer;
      transfer.push(e.buffer);
    }
    return this.run(msg, transfer);
  }

  cancel() {
    if (!this.worker || this.stopping) return;
    const p = this.pending;
    this.pending = null;
    this.onStage("cancelled");
    if (p) p.fail(new Error("cancelled"));
    if (!p || !this.flag) return this.drop();
    Atomics.store(this.flag, 0, 1);
    this.gone = new Promise((ok) => (this.goneOk = ok));
    this.stopping = setTimeout(() => this.drop(), this.opts.grace ?? GRACE);
  }

  drop() {
    clearTimeout(this.stopping);
    this.stopping = null;
    this.worker?.terminate();
    this.worker = null;
    this.onStage("terminated");
    this.goneOk?.();
  }
}
