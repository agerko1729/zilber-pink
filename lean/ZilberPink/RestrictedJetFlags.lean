import ZilberPink.RestrictedJetActions
import ZilberPink.RestrictedJetGauge

/-!
# A jet test bounds the possible drop of orbit dimension

The discrepancy need not take values in the larger group.
On the part of the germ where its normalization lies there,
the base parameters and the constrained flag return suffice.
-/

namespace ZilberPink.Coordinates.Jets

open Filter Module Tensor
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {C : Mat r} {G H : Set (Mat r)}
    {φ U : Vec k → Mat r} {p : Vec k → Vec d} {S : Vec d → Mat r}

theorem restricted_of_flag (hG : RationalGroup G) (D : LineDetector H) (hH : RationalGroup H)
    (hφ : AnalyticAt ℂ φ 0) (hφ₀ : (φ 0).det ≠ 0)
    (hp : AnalyticAt ℂ p 0) (hp₀ : p 0 = 0) (hS : AnalyticAt ℂ S 0)
    (hu : ∀ᶠ t in 𝓝 0, U t = (φ t)⁻¹ * S (p t)) (hu₀ : (U 0).det ≠ 0)
    (hC : C.det ≠ 0) (he : ∀ q, step a (U 0) q = step a C q) (hv : Balanced w a C D.v)
    (hf : ∀ᶠ t in 𝓝 0, ∀ s, Tensor.weight w a s < 0 → (rho D.m D.k (U t)⁻¹).mulVec D.v s = 0) :
    ∃ m : ℕ, RestrictedParameters G φ m ∧
      (m:ℤ) + Filtered.rank (parabolicSpace a (U 0)) (lieSpace hG) ≤
        d + finrank ℂ (lieSpace hG) + Filtered.rank (parabolicSpace a (U 0)) (lieSpace hH) := by
  have hi : AnalyticAt ℂ (fun t => (φ t)⁻¹) 0 := by
    apply Variation.ArithmeticPatch.analyticAt_matrix
    exact analytic_inverse_frame
      (fun i j => ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.analyticAt _).comp hφ) hφ₀
  have ha : AnalyticAt ℂ U 0 := (hi.fun_mul (hS.comp_of_eq hp hp₀)).congr (hu.mono fun _ h => h.symm)
  obtain ⟨B,T,ht,ht₀,hB,h⟩ := exists_flag_return D hH ha hu₀ hC he hv hf
  let F := fun t => (φ 0)⁻¹ * S t * (U 0)⁻¹
  have hF : AnalyticAt ℂ F 0 := (analyticAt_const.fun_mul hS).fun_mul analyticAt_const
  have hF₀ : F 0 = 1 := by
    have heq := hu.self_of_nhds
    rw [hp₀] at heq
    simp only [F,← heq,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu₀)]
  obtain ⟨W⟩ := exists_weights a
  let A := (negative w (U 0) W).toContinuousLinearMap
  let P := parabolicSpace a (U 0)
  have hA (v : Mat r) : A v = 0 ↔ v ∈ P := negative_zero w (U 0) W (isUnit_iff_ne_zero.mpr hu₀) v
  have h₁ : A 1 = 0 := (hA _).mpr (by intro q v hv; simpa using hv)
  rw [← parabolicSpace_eq_of_step_eq he] at hB
  apply restricted_of_return hG hH A B P P hp hp₀ hF hF₀ ht ht₀ (hi.fun_mul analyticAt_const)
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hφ₀)) (fun v => (hA v).mp) hB
  filter_upwards [hu,h] with t hu h _
  refine ⟨h.1,?_,h.2.2⟩
  have heq : T t * ((φ t)⁻¹ * φ 0) * F (p t) = T t * U t * (U 0)⁻¹ := by
    rw [hu]
    simp only [F,mul_assoc,Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hφ₀)]
  rw [heq,h₁]
  exact (hA _).mpr h.2.1

end
end ZilberPink.Coordinates.Jets
