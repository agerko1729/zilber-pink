import ZilberPink.MUBased
import ZilberPink.MMMonodromy

/-!
# Uniqueness with a specified bracket

A faithful target adjoint identifies vectors with their
bracket operators. Joint normalization intertwines the
actions on those operators, so it intertwines the actions
on the vectors. Fullness of the target group is unnecessary.
-/

namespace ZilberPink.Coordinates.Variation

open Set EndHodge HodgeSum Matrix

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s} {x z : X} {F : Mat r →ₗ[ℂ] Mat s}

theorem LoopMap.intertwines_of_bracket (h : V.LoopMap W z F) (hw : V.weight = W.weight) (hs : M.Smooth)
    {D : Matrix (Fin (r*r)) (Fin r) ℂ} {E : Matrix (Fin (s*s)) (Fin s) ℂ}
    {A : Matrix (Fin s) (Fin r) ℂ} (he : Function.Injective E.mulVec)
    (hd : ∀ v, unpack (D.mulVec v) ∈ V.loopSpan z)
    (ha : ∀ v, F (unpack (D.mulVec v)) = unpack (E.mulVec (A.mulVec v)))
    {B : Mat r} {C : Mat s} (hu : block B C ∈ (V.directSum W hw).genericGroup z)
    (hb : D * B = action B * D) (hc : E * C = action C * E) : A * B = C * A := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  apply he
  apply (unpackEquiv s).injective
  change unpack (E.mulVec ((A * B).mulVec v)) = unpack (E.mulVec ((C * A).mulVec v))
  rw [← mulVec_mulVec v A B, ← ha, mulVec_mulVec, hb, ← mulVec_mulVec, action, unpack_mulVec,
    (h.equivariant hw hs hu (hd v)).2, ha]
  rw [← mulVec_mulVec v C A, mulVec_mulVec (A.mulVec v) E C, hc, ← mulVec_mulVec, action, unpack_mulVec]

namespace MonodromySplit

variable {hs : M.Smooth} (D : V.MonodromySplit hs z)

theorem bracketMatrix_transported_torus (δ : Path (M.point x) (M.point z)) {t : ℂ} (ht : t ≠ 0) :
    let B := torusOperator 0 D.moving.label (D.moving.variation.transportedFrame δ).val t
    D.E.bracketMatrix * B = action B * D.E.bracketMatrix := by
  let U := D.moving.variation
  let B := torusOperator 0 D.moving.label (D.moving.H x x) t
  let e := U.transportChange δ
  have he : torusOperator 0 D.moving.label (U.transportedFrame δ).val t = e.l * B * e.v := by
    change torusOperator 0 D.moving.label (e.l * D.moving.H x x) t = e.l * B * e.v
    simp only [torusOperator, Matrix.mul_inv_rev, B, Matrix.inv_eq_right_inv e.lv, mul_assoc]
  have ho : D.E.bracketMatrix * e.v = action e.v * D.E.bracketMatrix := by
    simpa only [transportChange_symm, RationalChange.inv_l] using D.bracketMatrix_transport δ.symm
  have hl : D.E.bracketMatrix * e.l = action e.l * D.E.bracketMatrix := D.bracketMatrix_transport δ
  have hb : D.E.bracketMatrix * B = action B * D.E.bracketMatrix := D.bracketMatrix_torus (U.covers x) ht
  dsimp only
  rw [he, action_mul, action_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hl,
    Matrix.mul_assoc (action e.l), hb]
  simp only [Matrix.mul_assoc, ho]

theorem weightZeroMap_of_loop_bracket {F : Mat D.s →ₗ[ℂ] Mat s} (h : D.moving.variation.LoopMap W z F)
    (hw : W.weight = 0) {A : Matrix (Fin s) (Fin D.s) ℂ} {E : Matrix (Fin (s*s)) (Fin s) ℂ}
    (he : Function.Injective E.mulVec)
    (ha : ∀ v, F (unpack (D.E.bracketMatrix.mulVec v)) = unpack (E.mulVec (A.mulVec v)))
    (δ : Path (M.point x) (M.point z))
    (hb : ∀ t ≠ 0, let C := torusOperator 0 W.label (W.transportedFrame δ).val t
      E * C = action C * E) :
    WeightZeroMap A D.moving.label (D.moving.variation.transportedFrame δ).val W.label (W.transportedFrame δ).val := by
  intro t ht
  let U := D.moving.variation
  have hd (v : Vec D.s) : unpack (D.E.bracketMatrix.mulVec v) ∈ U.loopSpan z := by
    apply U.lie_le_loopSpan z
    change D.E.bracketMatrix.mulVec v ∈ D.moving.variation.monodromySpace z
    rw [← D.bracketMatrix_range]
    exact ⟨v, rfl⟩
  have hu := U.joint_transported_torus W hw.symm δ ht
  simp only [hw] at hu
  exact h.intertwines_of_bracket hw.symm hs he hd ha hu (D.bracketMatrix_transported_torus δ ht) (hb t ht)

end MonodromySplit
end ZilberPink.Coordinates.Variation
