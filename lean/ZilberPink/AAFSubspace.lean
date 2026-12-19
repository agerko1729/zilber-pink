import ZilberPink.AAFProjection
import ZilberPink.AAFEnd

/-!
# Transporting an invariant Hodge subspace

A loop-stable subspace preserved by the torus at one point
is preserved by every transported torus. Conjugate a loop
projection and compare its images using the fixed part theorem.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z x : X}

include hs

theorem transported_stable_of_loop (U : Submodule ℂ (Vec r))
    (hu : ∀ e ∈ V.monodromyGroup z, MapsTo e.l.mulVec U U) {t : ℂ} (ht : t ≠ 0)
    (hU : MapsTo (torusOperator V.weight V.label (V.H z z) t).mulVec U U)
    (γ : Path (M.point x) (M.point z)) :
    MapsTo (torusOperator V.weight V.label (V.transportedFrame γ).val t).mulVec U U := by
  obtain ⟨P, hp, hp', hc⟩ := V.exists_loop_projection hs z U hu
  let A := torusOperator V.weight V.label (V.transportedFrame γ).val t
  let B := torusOperator V.weight V.label (V.H z z) t
  have ha : A.det ≠ 0 := torus_invertible _ _ _ (V.transportedFrame γ).property
    (torusOperator_mem _ _ _ (V.transportedFrame γ).property ht)
  have he : A * P * A⁻¹ = B * P * B⁻¹ := V.fixed_conjugate γ hs hc ht
  have he' : A * P = B * P * (B⁻¹ * A) := by
    rw [← mul_assoc, ← he, mul_assoc, A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr ha), mul_one]
  intro v hv
  change A.mulVec v ∈ U
  rw [← hp' _ hv, Matrix.mulVec_mulVec, he', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact hU (hp _)

end ZilberPink.Coordinates.Variation
