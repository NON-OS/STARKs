// NONOS Operating System (AGPL-3.0-or-later)
//
// The wasm T1 prover under Node: checks the batched keccak-f against the
// scalar one, proves the pinned statement once, and exits 1 unless both hold
// and the proof equals spec/t1/proof.bin byte for byte.
//
//   node nox_prove_wasm/js/check.mjs <nox_prove_wasm.wasm>

import { readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const here = dirname(fileURLToPath(import.meta.url));
const pinned = readFileSync(join(here, "..", "..", "spec", "t1", "proof.bin"));
// Each phase end as the module reports it (env.np_phase), with its time;
// `stop` set to a phase number makes the hook stop the proof there.
let marks = [], stop = 0;
const np_phase = (ph) => (marks.push([ph, performance.now()]), ph === stop ? 0 : 1);
const { instance } = await WebAssembly.instantiate(readFileSync(process.argv[2]), { env: { np_phase } });
const x = instance.exports;
const lanes = x.np_keccak_check(1000) === 1;
console.log(`batched keccak-f equals the scalar one on 1000 batches: ${lanes}`);
const cap = 1 << 17;
const buf = x.np_alloc(cap);
const t = performance.now();
marks = [];
const n = x.np_prove_example(buf, cap);
const share = marks.map(([ph, at], i) => `${ph}:${(100 * (at - (i ? marks[i - 1][1] : t)) / (performance.now() - t)).toFixed(1)}%`);
const phases = marks.map((m) => m[0]).join(",") === "1,2,3,4,5,6";
console.log(`phases ${phases}, share of the wall time per phase ${share.join(" ")}`);
const s = ((performance.now() - t) / 1000).toFixed(3);
const proof = new Uint8Array(x.memory.buffer, buf, Math.min(n, cap));
const same = n === pinned.length && proof.every((b, j) => b === pinned[j]);
console.log(`wasm T1 prover: ${n} B in ${s} s, equal to spec/t1/proof.bin: ${same}`);

// The user transfer of spec/t1-user from its NPW1 bytes, and each invalid
// witness refused with the code its file name carries; the input is zeroed.
import { readdirSync } from "node:fs";
const user = join(here, "..", "..", "spec", "t1-user");
const entropy = new TextEncoder().encode("t1 user golden vector");
const call = (npw) => {
  const p = x.np_alloc(npw.length), e = x.np_alloc(entropy.length);
  new Uint8Array(x.memory.buffer, p, npw.length).set(npw);
  new Uint8Array(x.memory.buffer, e, entropy.length).set(entropy);
  const r = x.np_prove_witness(p, npw.length, e, entropy.length, buf, cap);
  const zeroed = new Uint8Array(x.memory.buffer, p, npw.length).every((b) => b === 0);
  return { r, zeroed, bytes: r > 0 ? new Uint8Array(x.memory.buffer, buf, r).slice() : null };
};
const want = readFileSync(join(user, "proof.bin"));
const u = call(readFileSync(join(user, "witness.npw")));
let good = u.zeroed && u.r === want.length && u.bytes.every((b, j) => b === want[j]);
console.log(`user transfer from NPW1: ${u.r} B, equal to spec/t1-user/proof.bin: ${good}`);
for (const f of readdirSync(join(user, "invalid")).sort()) {
  const v = call(readFileSync(join(user, "invalid", f)));
  const ok = v.zeroed && v.r === -Number(f.split("-")[0]);
  console.log(`  ${f}: refused with ${-v.r}, input zeroed ${v.zeroed}: ${ok}`);
  good &&= ok;
}
// Stopped by the hook at each phase: refused with 12, input zeroed.
for (stop = 1; stop <= 6; stop++) {
  const v = call(readFileSync(join(user, "witness.npw")));
  const ok = v.zeroed && v.r === -12;
  console.log(`  stopped at phase ${stop}: refused with ${-v.r}, input zeroed ${v.zeroed}: ${ok}`);
  good &&= ok;
}
process.exit(same && lanes && phases && good ? 0 : 1);
