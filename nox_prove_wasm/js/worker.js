// NONOS Operating System (AGPL-3.0-or-later)
//
// One Web Worker of the threaded T1 prover. Every worker instantiates the
// same module over the one shared memory the page made. The prover worker
// gives itself a thread-local block, allocates a stack and a thread-local
// block for each helper, registers the pool and proves on request; a helper
// takes its stack and block, then waits in np_worker for job indices.

const STACK = 1 << 20;

onmessage = async ({ data }) => {
  const { module, memory } = data;
  const x = (await WebAssembly.instantiate(module, { env: { memory, np_phase: () => 1 } })).exports;
  const tls = () => {
    const size = x.__tls_size.value, align = Math.max(x.__tls_align.value, 8);
    return size ? x.np_alloc(size + align) + align - 1 & ~(align - 1) : 0;
  };
  if (data.role === "helper") {
    x.__stack_pointer.value = data.stack + STACK;
    if (data.tls) x.__wasm_init_tls(data.tls);
    postMessage({ ready: true });
    x.np_worker();
    return;
  }
  const own = tls();
  if (own) x.__wasm_init_tls(own);
  const helpers = [];
  for (let i = 1; i < data.threads; i++) helpers.push({ stack: x.np_alloc(STACK), tls: tls() });
  postMessage({ helpers });
  onmessage = ({ data: cmd }) => {
    if (cmd.go) {
      if (data.threads > 1) x.np_set_pool(data.threads);
      const cap = 1 << 17, buf = x.np_alloc(cap);
      const t = performance.now();
      const n = x.np_prove_example(buf, cap);
      const ms = performance.now() - t;
      const proof = n > 0 && n <= cap ? Array.from(new Uint8Array(memory.buffer, buf, n).slice()) : null;
      postMessage({ ms, n, proof });
    }
  };
};
