import ZilberPink.AAYMarking
import ZilberPink.FlagOrbitDerivative

/-!
# Returning the flag by a strictly lowering group element
-/

namespace ZilberPink.Coordinates.Jets

open Filter Module Tensor
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r k : ℕ} {w : ℤ} {a : Fin r → ℤ} {C : Mat r} {H : Set (Mat r)}

private theorem negative_strict (W : Weights a) (hC : C.det ≠ 0) (X : Mat r)
    (h : ∀ i j, a j ≤ a i → sandwich C⁻¹ C X i j = 0) :
    negative w C W X = X := by
  have hu := isUnit_iff_ne_zero.mpr hC
  apply sandwich_inj hu
  ext i j
  rw [negative_entry w C W hu]
  split_ifs with h'
  · rfl
  exact (h i j (le_of_not_gt h')).symm

theorem exists_flag_return (D : LineDetector H) (hH : RationalGroup H)
    {U : Vec k → Mat r} (hu : AnalyticAt ℂ U 0) (h₀ : (U 0).det ≠ 0)
    (hC : C.det ≠ 0) (he : ∀ p, step a (U 0) p = step a C p) (hv : Balanced w a C D.v)
    (hf : ∀ᶠ t in 𝓝 0, ∀ s, Tensor.weight w a s < 0 → (rho D.m D.k (U t)⁻¹).mulVec D.v s = 0) :
    ∃ (B : Mat r →L[ℂ] Mat r) (T : Vec k → Mat r), AnalyticAt ℂ T 0 ∧ T 0 = 1 ∧
      (∀ v ∈ parabolicSpace a C, B v = 0 → v = 0) ∧
      ∀ᶠ t in 𝓝 0, T t ∈ H ∧ T t * U t * (U 0)⁻¹ ∈ parabolicSpace a (U 0) ∧ B (T t) = B 1 := by
  obtain ⟨W⟩ := exists_weights a
  let L := negative w C W
  let B := LinearMap.toContinuousLinearMap (LinearMap.id - L)
  have hh (i j) : AnalyticAt ℂ (fun t => U t i j) 0 :=
    ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.analyticAt _).comp hu
  obtain ⟨R,hR,hR₀,h⟩ := D.exists_lower_gauge hH hC hh h₀ he hv hf
  let T := fun t => C * R t * C⁻¹
  have hc := isUnit_iff_ne_zero.mpr hC
  have hu₀ := isUnit_iff_ne_zero.mpr h₀
  have ht : AnalyticAt ℂ T 0 :=
    (analyticAt_const.fun_mul (Variation.ArithmeticPatch.analyticAt_matrix hR)).fun_mul analyticAt_const
  refine ⟨B,T,ht,by simp [T,hR₀,Matrix.mul_nonsing_inv _ hc],?_,?_⟩
  · intro v hv h
    change v - L v = 0 at h
    rw [show L v = 0 from (negative_zero w C W hc v).mpr hv,sub_zero] at h
    exact h
  filter_upwards [h] with t h
  obtain ⟨hd,hl,hm,hs⟩ := h
  refine ⟨hm,?_,?_⟩
  · rintro p _ ⟨v,hv,rfl⟩
    have h' : (U t).mulVec v ∈ step a (C * (R t)⁻¹) p := (hs p).le ⟨v,hv,rfl⟩
    obtain ⟨u,hu,hu'⟩ := h'
    rw [he p]
    refine ⟨u,hu,?_⟩
    rw [Matrix.mulVec_mulVec,mul_assoc,Matrix.nonsing_inv_mul _ hu₀,mul_one,← Matrix.mulVec_mulVec,← hu',
      Matrix.mulVec_mulVec]
    simp only [T,mul_assoc,Matrix.nonsing_inv_mul_cancel_left _ _ hc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),mul_one]
  have heq : sandwich C⁻¹ C (T t - 1) = R t - 1 := by
    rw [map_sub]
    change C⁻¹ * (C * R t * C⁻¹) * C - C⁻¹ * 1 * C = _
    simp only [mul_assoc,Matrix.nonsing_inv_mul_cancel_left _ _ hc,Matrix.nonsing_inv_mul _ hc,mul_one]
  have hL : L (T t - 1) = T t - 1 := by
    apply negative_strict W hC
    intro i j hij
    rw [heq,Matrix.sub_apply,hl i j hij,sub_self]
  rw [← sub_eq_zero,← map_sub]
  change (T t - 1) - L (T t - 1) = 0
  rw [hL,sub_self]

end
end ZilberPink.Coordinates.Jets
