import ZilberPink.MUBased
import ZilberPink.HCSubobject

/-!
# From an inclusion on transported flags to local Hodge inclusions

The two filtrations must be transported along the same path.
Use a connected patch of the joint system.
-/

namespace ZilberPink.Coordinates.Variation

open Set HodgeSum

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (W : Variation M s) (hw : V.weight = W.weight) (hs : M.Smooth) (z : X)

include hs hw in
theorem subobject_of_transported (A : Matrix (Fin r) (Fin s) ℂ)
    (hr : ∀ σ : ℂ ≃+* ℂ, A.map σ = A) (hi : Function.Injective A.mulVec)
    (h : ∀ x (γ : Path (M.point x) (M.point z)) t, t ≠ 0 →
      A * torusOperator W.weight W.label (W.transportedFrame γ).val t =
        torusOperator V.weight V.label (V.transportedFrame γ).val t * A) :
    V.LocalHodgeSubobject W := by
  refine ⟨hw, fun x => ?_⟩
  let U := V.directSum W hw
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  let a := V.transportChange γ
  let b := W.transportChange γ
  refine ⟨x, x, a.v * A * b.l, ?_, ?_, ?_⟩
  · intro σ
    rw [Matrix.map_mul, Matrix.map_mul, hr, b.map_l_aut, show a.v.map σ = a.v from (a⁻¹).map_l_aut σ]
  · intro v w he
    have hb : b.l.mulVec v = b.l.mulVec w := by
      apply hi
      have hh := congrArg a.l.mulVec he
      simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, a.lv, Matrix.one_mul] using hh
    simpa only [Matrix.mulVec_mulVec, b.vl, Matrix.one_mulVec] using congrArg b.v.mulVec hb
  apply (U.open_connectedPatch hs x x (U.mem_connectedPatch x)).mono
  intro y hy
  have hp := U.connectedPatch_subset x hy
  refine ⟨hp.1, hp.2, fun t ht => ?_⟩
  obtain ⟨δ, hd⟩ := U.realizes_transported_pieces hy γ
  have hb : ((U.transportChange γ).l * U.H x y).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (U.transportChange γ).det_left_ne_zero (U.polarized x y hp).basis
  have he := torusOperator_eq_of_pieces_eq U.weight U.label U.label _ _ (U.transportedFrame δ).property hb hd t
  have ha' : (a.l * V.H x y).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero a.det_left_ne_zero (V.polarized x y hp.1).basis
  have hb' : (b.l * W.H x y).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero b.det_left_ne_zero (W.polarized x y hp.2).basis
  change torusOperator V.weight (Fin.append V.label W.label) ((V.directSum W hw).transportedFrame δ).val t =
    torusOperator V.weight (Fin.append V.label W.label)
      (((V.directSum W hw).transportChange γ).l * block (V.H x y) (W.H x y)) t at he
  rw [directSum_transport, directSum_transportedFrame, block_mul,
    torus_block _ _ _ (V.transportedFrame δ).property (W.transportedFrame δ).property,
    torus_block _ _ _ ha' hb'] at he
  have hv := congrArg firstMat he
  have hu := congrArg secondMat he
  simp only [firstMat_block] at hv
  simp only [secondMat_block, hw] at hu
  have hh := h y δ t ht
  rw [hv, hu] at hh
  have ht' := congrArg (fun T : Matrix (Fin r) (Fin s) ℂ => a.v * T * b.l) hh
  simp only [torusOperator, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv a.lv,
    Matrix.inv_eq_right_inv b.lv, Matrix.mul_assoc, b.vl, Matrix.mul_one] at ht'
  rw [← Matrix.mul_assoc a.v a.l, a.vl, Matrix.one_mul] at ht'
  simpa only [torusOperator, Matrix.mul_assoc] using ht'

end ZilberPink.Coordinates.Variation
