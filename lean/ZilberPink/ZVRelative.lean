import ZilberPink.ZVMotion

/-!
# Comparing two nearby markings

Take both differentials at the same reference point.
A uniform error from the identity bounds the inverse
differential, so the relative motion has small dilatation.
-/

namespace ZilberPink.Energy.Cut.MarkedMotion

open Set Filter Hermitian

variable {F Ω Θ Ξ : Type*} [TopologicalSpace Ω] [TopologicalSpace Θ] [TopologicalSpace Ξ]
  {X : FlatCover F Ω} {Y : FlatCover F Θ} {Z : FlatCover F Ξ} {δ : ℝ}

theorem bounded_of_near (φ : MarkedMotion X Y) (hδ : δ ≤ 1/4)
    (h : ∀ z ∈ X.base, ‖fderiv ℝ φ.forward.base z - ContinuousLinearMap.id ℝ ℂ‖ ≤ δ) :
    φ.forward.Bounded (1+9*δ) :=
  fun _ hz => Dilatation.near_identity (h _ hz) hδ

private theorem inverse_norm {L M : ℂ →L[ℝ] ℂ} (h : L.comp M = ContinuousLinearMap.id ℝ ℂ)
    (hl : ‖L - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/2) : ‖M‖ ≤ 2 := by
  have he : (L - ContinuousLinearMap.id ℝ ℂ).comp M = ContinuousLinearMap.id ℝ ℂ - M := by
    rw [ContinuousLinearMap.sub_comp,h,ContinuousLinearMap.id_comp]
  have hi := ((L - ContinuousLinearMap.id ℝ ℂ).opNorm_comp_le M).trans
    (mul_le_mul_of_nonneg_right hl (norm_nonneg M))
  rw [he,norm_sub_rev] at hi
  have hh := norm_sub_norm_le M (ContinuousLinearMap.id ℝ ℂ)
  rw [ContinuousLinearMap.norm_id] at hh
  linarith

theorem bounded_relative (φ : MarkedMotion X Y) (ψ : MarkedMotion X Z)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/8)
    (h : ∀ z ∈ X.base, ‖fderiv ℝ φ.forward.base z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/2)
    (h' : ∀ z ∈ X.base, ‖fderiv ℝ ψ.forward.base z - fderiv ℝ φ.forward.base z‖ ≤ δ) :
    (φ.symm.trans ψ).forward.Bounded (1+18*δ) := by
  rw [show 1+18*δ = 1+9*(2*δ) by ring]
  refine (φ.symm.trans ψ).bounded_of_near (by linarith) fun z hz => ?_
  let x := φ.backward.base z
  have hx : x ∈ X.base := φ.backward.bij.mapsTo hz
  let L := fderiv ℝ φ.forward.base x
  let N := fderiv ℝ ψ.forward.base x
  let M := fderiv ℝ φ.backward.base z
  have hi : L.comp M = ContinuousLinearMap.id ℝ ℂ := φ.inverse_derivative hz
  have hm : ‖M‖ ≤ 2 := inverse_norm hi (h x hx)
  have he : fderiv ℝ (φ.symm.trans ψ).forward.base z = N.comp M :=
    fderiv_comp z ((ψ.forward.smooth x hx).differentiableAt one_ne_zero)
      ((φ.backward.smooth z hz).differentiableAt one_ne_zero)
  rw [he,← hi,← ContinuousLinearMap.sub_comp]
  exact ((N-L).opNorm_comp_le M).trans ((mul_le_mul (h' x hx) hm (norm_nonneg _) hδ).trans_eq (mul_comm ..))

end ZilberPink.Energy.Cut.MarkedMotion
