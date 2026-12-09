// NONOS Operating System (AGPL-3.0-or-later)
//
// The wasm prover under a phone profile, an EMULATION: headless Chromium with
// the Pixel 7 device descriptor of playwright (viewport, user agent, touch)
// and CDP CPU throttling at RATE times. It is not a phone: the throttle slows
// the cores of this machine, it does not model the cores, caches or memory of a phone.
//
// Two proofs, RUNS times each, every run in a fresh page:
//   t1    np_prove_example, the pinned statement of spec/t1
//   user  np_prove_witness, the user transfer of spec/t1-user (the pool
//         transfer: same AIR, set and wire), from its golden entropy
// Each run checks the proof against the pinned bytes and records the wall
// time, the wasm memory after the proof (memory only grows, so this is its
// peak), and the longest gap of a 16 ms heartbeat on the main thread.
// A last run per proof moves the prover to a Worker and records the longest
// gap of the same heartbeat (CDP throttling does not reach a Worker, so its
// time is unthrottled), and one more run takes a CPU
// profile (CDP Profiler) for the hot functions.
//
//   node nox_prove_wasm/js/phone.mjs <nox_prove_wasm.wasm> [runs] [rate]

import { readFileSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const require = createRequire(import.meta.url);
const { chromium, devices } = require("playwright");
const here = dirname(fileURLToPath(import.meta.url));
const spec = (p) => Array.from(readFileSync(join(here, "..", "..", "spec", p)));
const wasm = Array.from(readFileSync(process.argv[2]));
const runs = Number(process.argv[3] ?? 5);
const rate = Number(process.argv[4] ?? 4);
const cases = {
  t1: { want: spec("t1/proof.bin") },
  user: { want: spec("t1-user/proof.bin"), npw: spec("t1-user/witness.npw"),
    entropy: Array.from(Buffer.from("t1 user golden vector")) },
};

// The prover, as a function of the module exports; runs in a page or a Worker.
const PROVE = `(x, c) => {
  const cap = 1 << 17, out = x.np_alloc(cap);
  const put = (a) => { const p = x.np_alloc(a.length); new Uint8Array(x.memory.buffer, p, a.length).set(a); return p; };
  const t = performance.now();
  const n = c.npw ? x.np_prove_witness(put(c.npw), c.npw.length, put(c.entropy), c.entropy.length, out, cap)
                  : x.np_prove_example(out, cap);
  const ms = performance.now() - t;
  const p = n > 0 && n <= cap ? Array.from(new Uint8Array(x.memory.buffer, out, n)) : [];
  const same = p.length === c.want.length && p.every((b, j) => b === c.want[j]);
  return { ms, same, mem: x.memory.buffer.byteLength };
}`;

async function page(browser, mode, c) {
  const ctx = await browser.newContext({ ...devices["Pixel 7"] });
  const pg = await ctx.newPage();
  const cdp = await ctx.newCDPSession(pg);
  await cdp.send("Emulation.setCPUThrottlingRate", { rate });
  if (mode === "profile") {
    await cdp.send("Profiler.enable");
    await cdp.send("Profiler.setSamplingInterval", { interval: 500 });
    await cdp.send("Profiler.start");
  }
  const r = await pg.evaluate(async ({ bytes, c, mode, PROVE }) => {
    const prove = eval(PROVE);
    if (mode === "worker") {
      const src = `onmessage = async (e) => { const prove = ${PROVE};
        const { instance } = await WebAssembly.instantiate(new Uint8Array(e.data.bytes), { env: { np_phase: () => 1 } });
        postMessage(prove(instance.exports, e.data.c)); };`;
      const w = new Worker(URL.createObjectURL(new Blob([src])));
      let last = performance.now(), gap = 0;
      const beat = setInterval(() => { const t = performance.now(); gap = Math.max(gap, t - last); last = t; }, 16);
      const res = await new Promise((ok) => { w.onmessage = (e) => ok(e.data); w.postMessage({ bytes, c }); });
      clearInterval(beat);
      return { ...res, gap };
    }
    const { instance } = await WebAssembly.instantiate(new Uint8Array(bytes), { env: { np_phase: () => 1 } });
    let last = performance.now(), gap = 0;
    const beat = setInterval(() => { const t = performance.now(); gap = Math.max(gap, t - last); last = t; }, 16);
    await new Promise((ok) => setTimeout(ok, 50));
    const res = prove(instance.exports, c);
    await new Promise((ok) => setTimeout(ok, 50));
    clearInterval(beat);
    return { ...res, gap, agent: navigator.userAgent };
  }, { bytes: wasm, c, mode, PROVE });
  if (mode === "profile") r.profile = (await cdp.send("Profiler.stop")).profile;
  await ctx.close();
  return r;
}

/// Self time per function name, as a share of the samples.
function hot(profile) {
  const byId = new Map(profile.nodes.map((n) => [n.id, n]));
  const self = new Map();
  for (const id of profile.samples) {
    const f = byId.get(id).callFrame.functionName || "(anonymous)";
    self.set(f, (self.get(f) ?? 0) + 1);
  }
  const total = profile.samples.length;
  return [...self].sort((a, b) => b[1] - a[1]).slice(0, 8).map(([f, n]) => `${(100 * n / total).toFixed(1)}%  ${f}`);
}

const browser = await chromium.launch();
const stat = (a) => { const s = [...a].sort((x, y) => x - y); return [s[0], s[s.length >> 1], s[s.length - 1]]; };
const lines = [`chromium ${browser.version()}, Pixel 7 emulation, CPU throttle ${rate}x, ${runs} runs`];
for (const [name, c] of Object.entries(cases)) {
  const rs = [];
  for (let i = 0; i < runs; i++) rs.push(await page(browser, "main", c));
  if (!rs.every((r) => r.same)) throw new Error(`${name}: a proof differs from the pinned bytes`);
  const [lo, mid, hi] = stat(rs.map((r) => r.ms / 1000));
  const w = await page(browser, "worker", c);
  const p = await page(browser, "profile", c);
  lines.push(`${name}: wall min ${lo.toFixed(2)} s, median ${mid.toFixed(2)} s, max ${hi.toFixed(2)} s; ` +
    `wasm memory ${(Math.max(...rs.map((r) => r.mem)) / 2 ** 20).toFixed(1)} MiB; ` +
    `main thread longest heartbeat gap ${(Math.max(...rs.map((r) => r.gap)) / 1000).toFixed(2)} s`);
  lines.push(`${name} in a Worker (the throttle does not reach it): ${(w.ms / 1000).toFixed(2)} s, main thread longest heartbeat gap ${w.gap.toFixed(0)} ms, same ${w.same}`);
  lines.push(`${name} hot functions (self time):`, ...hot(p.profile).map((l) => `  ${l}`));
  if (name === "t1") lines.splice(1, 0, `agent: ${rs[0].agent}`);
}
await browser.close();
console.log(lines.join("\n"));
if (process.argv[5]) writeFileSync(process.argv[5], lines.join("\n") + "\n");
