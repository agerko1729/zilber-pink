import ZilberPink.MTBlock
import ZilberPink.AnalyticZeroSet

/-!
# Direct sum of two integral variations

The local markings use the intersection of the patches.
The polarizations and the holomorphic frames combine in
blocks. Both summands have the same weight.
-/

namespace ZilberPink.Coordinates

open Set Filter HodgeSum
open scoped Topology

variable {r s d : ℕ} {a : Fin r → ℤ} {b : Fin s → ℤ} {A : Mat r} {B : Mat s}
    {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {R : Matrix (Fin s) (Fin s) ℚ}

theorem Polarized.block (hA : Polarized w a Q A) (hB : Polarized w b R B) :
    Polarized w (Fin.append a b) (HodgeSum.block Q R) (HodgeSum.block A B) where
  basis := by rw [block_det]; exact mul_ne_zero hA.basis hB.basis
  nondegenerate := by rw [block_det]; exact mul_ne_zero hA.nondegenerate hB.nondegenerate
  parity i j := by
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [block_ll, block_lr, block_rl, block_rr, mul_zero]
    · exact hA.parity _ _
    · exact hB.parity _ _
  realForm p v hv := by
    rw [mem_piece] at hv ⊢
    exact ⟨hA.realForm _ _ hv.1, hB.realForm _ _ hv.2⟩
  orthogonal p q v u hv hu hn := by
    rw [mem_piece] at hv hu
    rw [pairing_block, hA.orthogonal _ _ _ _ hv.1 hu.1 hn, hB.orthogonal _ _ _ _ hv.2 hu.2 hn, zero_add]
  positive p v hv hn := by
    rw [mem_piece] at hv
    rw [pairing_block, mul_add, Complex.add_re]
    change 0 < (Complex.I ^ (2 * p - w) * pairing Q (left v) (star (left v))).re +
      (Complex.I ^ (2 * p - w) * pairing R (right v) (star (right v))).re
    by_cases hl : left v = 0
    · have hr : right v ≠ 0 := fun he => hn (ext_vec hl he)
      simpa [hl, pairing] using hB.positive p _ hv.2 hr
    by_cases hr : right v = 0
    · simpa [hr, pairing] using hA.positive p _ hv.1 hl
    exact add_pos (hA.positive _ _ hv.1 hl) (hB.positive _ _ hv.2 hr)

theorem HodgeSum.piece_image {C T : Mat r} {D U : Mat s} {p : ℤ}
    (hl : T.mulVec '' piece a A p = piece a C p) (hr : U.mulVec '' piece b B p = piece b D p) :
    (block T U).mulVec '' piece (Fin.append a b) (block A B) p = piece (Fin.append a b) (block C D) p := by
  ext v
  rw [mem_piece, ← hl, ← hr]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [left_mulVec, right_mulVec]
    rw [mem_piece] at hu
    exact ⟨⟨_, hu.1, rfl⟩, ⟨_, hu.2, rfl⟩⟩
  · rintro ⟨⟨x, hx, ex⟩, ⟨y, hy, ey⟩⟩
    refine ⟨Fin.append x y, ?_, ext_vec ?_ ?_⟩
    · rw [mem_piece, left_append, right_append]
      exact ⟨hx, hy⟩
    · rwa [left_mulVec, left_append]
    · rwa [right_mulVec, right_append]

private theorem mem_step_zero (a : Fin r → ℤ) (A : Mat r) (p : ℤ) : (0 : Vec r) ∈ step a A p :=
  ⟨0, fun _ _ => rfl, Matrix.mulVec_zero _⟩

theorem HorizontalFrame.block {H C : Vec d → Mat r} {K D : Vec d → Mat s}
    (hc : HorizontalFrame a H C) (hd : HorizontalFrame b K D) :
    HorizontalFrame (Fin.append a b) (fun t => HodgeSum.block (H t) (K t))
      (fun t => HodgeSum.block (C t) (D t)) where
  analytic i j := by
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [block_ll, block_lr, block_rl, block_rr]
    · exact hc.analytic _ _
    · exact analyticAt_const
    · exact analyticAt_const
    · exact hd.analytic _ _
  flags := by
    filter_upwards [hc.flags, hd.flags] with t ht hu
    refine ⟨by rw [block_det]; exact mul_ne_zero ht.1 hu.1, fun p => ?_⟩
    ext v
    rw [mem_step, mem_step, ht.2, hu.2]
  horizontal v j := by
    rw [mem_step]
    induction j using Fin.addCases
    · rename_i j
      simp only [Fin.append_left, left, right, Function.comp_def, tangent, block_ll, block_rl, fderiv_const_apply,
        ContinuousLinearMap.zero_apply]
      exact ⟨hc.horizontal v j, mem_step_zero _ _ _⟩
    · rename_i j
      simp only [Fin.append_right, left, right, Function.comp_def, tangent, block_lr, block_rr, fderiv_const_apply,
        ContinuousLinearMap.zero_apply]
      exact ⟨mem_step_zero _ _ _, hd.horizontal v j⟩

namespace Variation

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (W : Variation M s) (he : V.weight = W.weight)

private theorem near₂ {x : X} {P Q R : X → Prop} (hp : M.Near x P) (hq : M.Near x Q)
    (h : ∀ y, P y → Q y → R y) : M.Near x R := by
  obtain ⟨j, hj, U, hU, hu⟩ := hp
  obtain ⟨S, hS, hs⟩ := hq.in_chart hj
  exact ⟨j, hj, U ∩ S, Filter.inter_mem hU hS, fun y hy hm => h y (hu y hy hm.1) (hs y hy hm.2)⟩

/-- Direct sum in the pointwise intersection of the two marking patches. -/
noncomputable def directSum : Variation M (r + s) where
  weight := V.weight
  label := Fin.append V.label W.label
  patch i := V.patch i ∩ W.patch i
  covers i := ⟨V.covers i, W.covers i⟩
  openPatch i x hx := near₂ (V.openPatch i x hx.1) (W.openPatch i x hx.2) fun _ h k => ⟨h, k⟩
  change i j x := block (V.change i j x) (W.change i j x)
  id_change i x hx := by rw [V.id_change i x hx.1, W.id_change i x hx.2, block_one]
  cocycle i j k x hi hj hk := by
    rw [block_mul, V.cocycle i j k x hi.1 hj.1 hk.1, W.cocycle i j k x hi.2 hj.2 hk.2]
  locallyConstant i j x hi hj :=
    near₂ (V.locallyConstant i j x hi.1 hj.1) (W.locallyConstant i j x hi.2 hj.2)
      fun _ h k => congrArg₂ block h k
  Q i := block (V.Q i) (W.Q i)
  H i x := block (V.H i x) (W.H i x)
  polarized i x hi := (V.polarized i x hi.1).block (he.symm ▸ W.polarized i x hi.2)
  isometry i j x hi hj v u := by
    simp only [block_map, pairing_block, left_mulVec, right_mulVec]
    exact congrArg₂ (· + ·) (V.isometry i j x hi.1 hj.1 _ _) (W.isometry i j x hi.2 hj.2 _ _)
  compatibility i j x hi hj p := by
    rw [block_map]
    exact piece_image (V.compatibility i j x hi.1 hj.1 p) (W.compatibility i j x hi.2 hj.2 p)
  transversality i d f hf hi := by
    obtain ⟨U, hU⟩ := V.transversality i d f hf (hi.mono fun _ h => h.1)
    obtain ⟨T, hT⟩ := W.transversality i d f hf (hi.mono fun _ h => h.2)
    exact ⟨fun t => block (U t) (T t), hU.block hT⟩

@[simp] theorem directSum_weight : (V.directSum W he).weight = V.weight := rfl

@[simp] theorem directSum_patch (i : X) : (V.directSum W he).patch i = V.patch i ∩ W.patch i := rfl

end Variation
end ZilberPink.Coordinates
