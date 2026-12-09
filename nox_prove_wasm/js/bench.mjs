// NONOS Operating System (AGPL-3.0-or-later)
//
// The wasm T1 prover in Chromium: the module is loaded in a page, the pinned
// statement proved RUNS times, each proof compared byte for byte with
// spec/t1/proof.bin, and the wall time of each prove printed with the median
// and p90. Nothing leaves the machine.
//
//   node nox_prove_wasm/js/bench.mjs <nox_prove_wasm.wasm> [runs]
//
// Needs the playwright package and its Chromium.

import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const require = createRequire(import.meta.url);
const { chromium } = require("playwright");
const here = dirname(fileURLToPath(import.meta.url));
const wasm = readFileSync(process.argv[2]);
const runs = Number(process.argv[3] ?? 10);
const pinned = readFileSync(join(here, "..", "..", "spec", "t1", "proof.bin"));

const browser = await chromium.launch();
const page = await browser.newPage();
const out = await page.evaluate(async ({ bytes, runs }) => {
  const { instance } = await WebAssembly.instantiate(new Uint8Array(bytes), { env: { np_phase: () => 1 } });
  const x = instance.exports;
  const cap = 1 << 17;
  const buf = x.np_alloc(cap);
  const times = [];
  let proof = null;
  for (let i = 0; i < runs; i++) {
    const t = performance.now();
    const n = x.np_prove_example(buf, cap);
    times.push(performance.now() - t);
    if (n === 0 || n > cap) return { error: `the prover returned ${n}` };
    const p = Array.from(new Uint8Array(x.memory.buffer, buf, n));
    if (proof === null) proof = p;
    else if (p.length !== proof.length || p.some((b, j) => b !== proof[j])) return { error: "two runs differ" };
  }
  return { times, proof, agent: navigator.userAgent, cores: navigator.hardwareConcurrency };
}, { bytes: Array.from(wasm), runs });
await browser.close();

if (out.error) {
  console.error(out.error);
  process.exit(1);
}
const same = out.proof.length === pinned.length && out.proof.every((b, j) => b === pinned[j]);
const t = [...out.times].sort((a, b) => a - b);
const q = (f) => t[Math.min(t.length - 1, Math.floor(f * t.length))];
console.log(`${out.agent}, ${out.cores} cores`);
console.log(`proof ${out.proof.length} B, equal to spec/t1/proof.bin: ${same}`);
console.log(`${runs} proves: median ${(q(0.5) / 1000).toFixed(3)} s, p90 ${(q(0.9) / 1000).toFixed(3)} s, ` +
  `min ${(t[0] / 1000).toFixed(3)} s`);
process.exit(same ? 0 : 1);
