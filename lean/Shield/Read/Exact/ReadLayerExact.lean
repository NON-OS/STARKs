-- NONOS Operating System (AGPL-3.0-or-later)

import Shield.Read.Proof

/-! The first declarations of `Shield.Read.Exact`, which imports this file: `readLayer_exact` to `readExt_exact`. -/

namespace Shield.Read

theorem readLayer_exact (b : ByteArray) : Exact b (readLayer b) layerW := by
  intro i a j h
  try dsimp only
  unfold readLayer at h
  rw [andThen_some] at h
  obtain ⟨v, j1, h1, h2⟩ := h
  rw [andThen_some] at h2
  obtain ⟨pa, j2, h3, h4⟩ := h2
  cases h4
  have e1 := many_fixed (fp2_exact b) 4 i h1
  have e2 := counted_exact (digest_exact b) j1 pa j h3
  try dsimp only at e1 e2
  rw [sumW_const] at e2
  refine ⟨?_, e2.2⟩
  show j = i + (16 * v.length + (4 + digestBytes * pa.length))
  rw [e1.1]
  omega

theorem readFriQuery_exact (b : ByteArray) : Exact b (readFriQuery b) friQueryW :=
  counted_exact (readLayer_exact b)

theorem readQuery_exact (b : ByteArray) (k : Nat) : Exact b (readQuery b k) queryW := by
  intro i a j h
  try dsimp only
  unfold readQuery at h
  rw [andThen_some] at h
  obtain ⟨deep, j1, h1, h⟩ := h
  rw [andThen_some] at h
  obtain ⟨ot, j0, h0, h⟩ := h
  rw [andThen_some] at h
  obtain ⟨dp, j2, h2, h⟩ := h
  rw [andThen_some] at h
  obtain ⟨tr, j3, h3, h⟩ := h
  rw [andThen_some] at h
  obtain ⟨tp, j4, h4, h⟩ := h
  rw [andThen_some] at h
  obtain ⟨comp, j5, h5, h⟩ := h
  rw [andThen_some] at h
  obtain ⟨cp, j6, h6, h⟩ := h
  cases h
  have e1 := fp2_exact b i deep j1 h1
  have e0 := many_fixed (fp2_exact b) k j1 h0
  have e2 := counted_exact (digest_exact b) j0 dp j2 h2
  have e3 := counted_exact (fp_exact b) j2 tr j3 h3
  have e4 := counted_exact (digest_exact b) j3 tp j4 h4
  have e5 := fp2_exact b j4 comp j5 h5
  have e6 := counted_exact (digest_exact b) j5 cp j h6
  try dsimp only at e1 e0 e2 e3 e4 e5 e6
  simp only [sumW_const] at e2 e3 e4 e6
  refine ⟨?_, e6.2⟩
  show j = i + (16 + 16 * ot.length + (4 + digestBytes * dp.length) + (4 + 8 * tr.length) +
    (4 + digestBytes * tp.length) + 16 + (4 + digestBytes * cp.length))
  omega

theorem readFri_exact (b : ByteArray) : Exact b (readFri b) friW := by
  intro i a j h
  try dsimp only
  unfold readFri at h
  rw [andThen_some] at h
  obtain ⟨roots, j1, h1, h⟩ := h
  rw [andThen_some] at h
  obtain ⟨final, j2, h2, h⟩ := h
  rw [andThen_some] at h
  obtain ⟨qs, j3, h3, h⟩ := h
  rw [andThen_some] at h
  obtain ⟨nonce, j4, h4, h⟩ := h
  cases h
  have e1 := counted_exact (digest_exact b) i roots j1 h1
  have e2 := counted_exact (fp2_exact b) j1 final j2 h2
  have e3 := counted_exact (readFriQuery_exact b) j2 qs j3 h3
  have e4 := u64_exact b j3 nonce j h4
  try dsimp only at e1 e2 e3 e4
  simp only [sumW_const] at e1 e2
  refine ⟨?_, e4.2⟩
  show j = i + ((4 + digestBytes * roots.length) + (4 + 16 * final.length) +
    (4 + sumW friQueryW qs) + 8)
  omega

theorem readExt_exact (b : ByteArray) (k : Nat) : Exact b (readExt b k) extW := by
  intro i a j h
  try dsimp only
  unfold readExt at h
  rw [andThen_some] at h
  obtain ⟨r1, j1, h1, h⟩ := h
  rw [andThen_some] at h
  obtain ⟨r2, j2, h2, h⟩ := h
  rw [andThen_some] at h
  obtain ⟨r3, j3, h3, h⟩ := h
  rw [andThen_some] at h
  obtain ⟨ood, j4, h4, h⟩ := h
  rw [andThen_some] at h
  obtain ⟨fri, j5, h5, h⟩ := h
  rw [andThen_some] at h
  obtain ⟨qs, j6, h6, h⟩ := h
  cases h
  have e1 := digest_exact b i r1 j1 h1
  have e2 := digest_exact b j1 r2 j2 h2
  have e3 := digest_exact b j2 r3 j3 h3
  have e4 := counted_exact (fp2_exact b) j3 ood j4 h4
  have e5 := readFri_exact b j4 fri j5 h5
  have e6 := counted_exact (readQuery_exact b k) j5 qs j h6
  try dsimp only at e1 e2 e3 e4 e5 e6
  simp only [sumW_const] at e4
  refine ⟨?_, e6.2⟩
  show j = i + (3 * digestBytes + (4 + 16 * ood.length) + friW fri + (4 + sumW queryW qs))
  omega

end Shield.Read
