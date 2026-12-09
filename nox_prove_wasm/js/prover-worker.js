// NONOS Operating System (AGPL-3.0-or-later)
//
// The page prover: one dedicated Worker, one thread, no shared memory, so a
// page needs no cross-origin isolation. The page never runs the module on
// its own thread. Messages in:
//   { init: bytes }                       instantiate the module
//   { prove: "example" }                  the pinned statement of spec/t1
//   { prove: "witness", npw, entropy? }   a user transfer from NPW1 bytes;
//                                         without entropy, 32 fresh bytes
//                                         from crypto.getRandomValues
// Messages out: { stage } as it moves (ready, proving), then one of
// { stage: "done", proof } or { stage: "refused", code }.
// The inputs are zeroed here once copied in, and the module zeroes its copy.

let x = null;

const put = (a) => {
  const p = x.np_alloc(a.length);
  new Uint8Array(x.memory.buffer, p, a.length).set(a);
  a.fill(0);
  return [p, a.length];
};

onmessage = async ({ data }) => {
  if (data.init) {
    x = (await WebAssembly.instantiate(data.init, {})).instance.exports;
    postMessage({ stage: "ready" });
    return;
  }
  postMessage({ stage: "proving" });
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
  const view = new Uint8Array(x.memory.buffer, out, cap);
  if (n > 0 && n <= cap) {
    const proof = view.slice(0, n);
    view.fill(0, 0, n);
    x.np_free(out, cap);
    postMessage({ stage: "done", proof: proof.buffer }, [proof.buffer]);
  } else {
    x.np_free(out, cap);
    postMessage({ stage: "refused", code: n > cap ? -10 : -n });
  }
};
