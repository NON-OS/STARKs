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
// Stages: loading, ready, proving, then done, refused or cancelled. A proof
// is one call into the module, so there is no finer progress inside it.
// cancel() terminates the Worker (and its helpers) at once and the next
// proof starts a fresh one; the module memory of the old Worker is not
// zeroed first (the call it held cannot be stopped to do so), and the
// browser frees it.

export class Prover {
  constructor(wasm, url, onStage = () => {}, opts = {}) {
    this.wasm = wasm;
    this.opts = opts;
    this.threads = 0;
    this.url = url;
    this.onStage = onStage;
    this.worker = null;
    this.pending = null;
  }

  start() {
    if (this.worker) return this.ready;
    this.onStage("loading");
    this.worker = new Worker(this.url);
    this.ready = new Promise((ok, fail) => {
      this.worker.onerror = (e) => fail(new Error(e.message));
      this.worker.onmessage = ({ data }) => {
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
    if (threaded && iso) {
      const threads = Math.max(2, Math.min(this.opts.threads ?? navigator.hardwareConcurrency ?? 4, 8));
      this.worker.postMessage({ init: threaded, threads, helper: new URL(helper, location.href).href });
    } else this.worker.postMessage({ init: this.wasm });
    return this.ready;
  }

  settle(f) {
    this.pending = null;
    f();
  }

  async run(msg, transfer = []) {
    if (this.pending) throw new Error("a proof is already running");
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
    if (!this.worker) return;
    this.worker.terminate();
    this.worker = null;
    const p = this.pending;
    this.pending = null;
    this.onStage("cancelled");
    if (p) p.fail(new Error("cancelled"));
  }
}
