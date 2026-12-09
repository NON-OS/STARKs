// NONOS Operating System (AGPL-3.0-or-later)
//
// The page prover: one dedicated Worker. The page never runs the module on
// its own thread. Messages in:
//   { init: bytes }                       one thread, no shared memory, no
//                                         header needs
//   { init: bytes, flag? }                with flag, a SharedArrayBuffer of 4
//                                         bytes (isolated pages only): set
//                                         to 1, the proof stops at the end
//                                         of the phase it is in, every prover
//                                         buffer cleared, refused with 12
//   { init: bytes, threads, helper }      the threaded build: this Worker
//                                         makes the shared memory and starts
//                                         threads - 1 helpers (worker.js at
//                                         the URL `helper`); only where the
//                                         page is cross-origin isolated
//   { prove: "example" }                  the pinned statement of spec/t1
//   { prove: "witness", npw, entropy? }   a user transfer from NPW1 bytes;
//                                         without entropy, 32 fresh bytes
//                                         from crypto.getRandomValues
// Messages out: { stage } as it moves (ready with its thread count,
// proving, phase with its number 1 to 6 as each ends), then
// { stage: "done", proof } or { stage: "refused", code }.
// Terminating this Worker ends its helpers with it. The inputs are zeroed
// here once copied in, and the module zeroes its copy.

const STACK = 1 << 20;
let x = null, memory = null, flag = null, stopped = false;

// The module calls this as each phase of a proof ends; 0 stops the proof.
const np_phase = (phase) => {
  postMessage({ stage: "phase", phase });
  stopped = flag !== null && Atomics.load(flag, 0) === 1;
  return stopped ? 0 : 1;
};

const put = (a) => {
  const p = x.np_alloc(a.length);
  new Uint8Array(memory.buffer, p, a.length).set(a);
  a.fill(0);
  return [p, a.length];
};

async function threaded(bytes, threads, helper) {
  const module = await WebAssembly.compile(bytes);
  memory = new WebAssembly.Memory({ initial: 512, maximum: 32768, shared: true });
  x = (await WebAssembly.instantiate(module, { env: { memory, np_phase } })).exports;
  const tls = () => {
    const size = x.__tls_size.value, align = Math.max(x.__tls_align.value, 8);
    return size ? (x.np_alloc(size + align) + align - 1) & ~(align - 1) : 0;
  };
  const own = tls();
  if (own) x.__wasm_init_tls(own);
  for (let i = 1; i < threads; i++) {
    const w = new Worker(helper);
    await new Promise((ok) => {
      w.onmessage = ok;
      w.postMessage({ module, memory, role: "helper", stack: x.np_alloc(STACK), tls: tls() });
    });
  }
  if (threads > 1) x.np_set_pool(threads);
}

onmessage = async ({ data }) => {
  if (data.init) {
    flag = data.flag ? new Int32Array(data.flag) : null;
    if (data.threads > 1) await threaded(data.init, data.threads, data.helper);
    else {
      x = (await WebAssembly.instantiate(data.init, { env: { np_phase } })).instance.exports;
      memory = x.memory;
    }
    postMessage({ stage: "ready", threads: data.threads > 1 ? data.threads : 1 });
    return;
  }
  postMessage({ stage: "proving" });
  stopped = false;
  const cap = 1 << 17, out = x.np_alloc(cap);
  let n;
  if (data.prove === "example") {
    n = x.np_prove_example(out, cap);
    if (n === 0) n = -10;
  } else {
    const npw = new Uint8Array(data.npw);
    const entropy = data.entropy ? new Uint8Array(data.entropy) : crypto.getRandomValues(new Uint8Array(32));
    const [pn, ln] = put(npw), [pe, le] = put(entropy);
    n = x.np_prove_witness(pn, ln, pe, le, out, cap);
    x.np_free(pn, ln);
    x.np_free(pe, le);
  }
  const view = new Uint8Array(memory.buffer, out, cap);
  if (n > 0 && n <= cap) {
    const proof = view.slice(0, n);
    view.fill(0, 0, n);
    x.np_free(out, cap);
    postMessage({ stage: "done", proof: proof.buffer }, [proof.buffer]);
  } else {
    x.np_free(out, cap);
    postMessage({ stage: "refused", code: stopped ? 12 : n > cap ? -10 : -n });
  }
};
