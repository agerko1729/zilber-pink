import ZilberPink.RestrictedJetEquations

/-!
# A jet bound in two moving groups

An auxiliary group element returns the moving flag to
its original position. Only the parameters where the
primary discrepancy belongs to the tested group enter
the dimension estimate.
-/

namespace ZilberPink.Coordinates.Jets

open Filter Module NormedSpace
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {d k r : ℕ} {G H : Set (Mat r)} (hG : RationalGroup G) (hH : RationalGroup H)
    (A B : Mat r →L[ℂ] Mat r) (P Q : Submodule ℂ (Mat r))
    {φ T : Vec k → Mat r} {p : Vec k → Vec d} {F : Vec d → Mat r}

theorem restricted_of_return (hp : AnalyticAt ℂ p 0) (hp₀ : p 0 = 0)
    (hf : AnalyticAt ℂ F 0) (hf₀ : F 0 = 1) (ht : AnalyticAt ℂ T 0) (ht₀ : T 0 = 1)
    (ha : AnalyticAt ℂ (fun t => (φ t)⁻¹ * φ 0) 0) (ha₀ : (φ 0)⁻¹ * φ 0 = 1)
    (hA : ∀ v, A v = 0 → v ∈ P) (hB : ∀ v ∈ Q, B v = 0 → v = 0)
    (he : ∀ᶠ t in 𝓝 0, (φ t)⁻¹ * φ 0 ∈ G →
      T t ∈ H ∧ A (T t * ((φ t)⁻¹ * φ 0) * F (p t)) = A 1 ∧ B (T t) = B 1) :
    ∃ m : ℕ, RestrictedParameters G φ m ∧
      (m:ℤ) + Filtered.rank P (lieSpace hG) ≤ d + finrank ℂ (lieSpace hG) + Filtered.rank Q (lieSpace hH) := by
  let U := lieSpace hG
  let V := lieSpace hH
  let R := fun t => (φ t)⁻¹ * φ 0
  let f := returnTest U V A B F
  obtain ⟨L,hL,hL₀,heL⟩ := hG.exists_local_exp
  obtain ⟨K,hK,hK₀,heK⟩ := hH.exists_local_exp
  let b := fun t => (p t,L (R t),K (T t))
  have hb : AnalyticAt ℂ b 0 := hp.prod ((hL.comp_of_eq ha ha₀).prod (hK.comp_of_eq ht ht₀))
  have hb₀ : b 0 = 0 := by simp only [b,R,hp₀,ht₀,ha₀,hL₀,hK₀]; rfl
  refine ⟨finrank ℂ (fderiv ℂ f 0).toLinearMap.ker,?_,returnTest_dimension U V A B F hf hf₀ P Q hA hB⟩
  apply restrictedParameters_of_equations hb hb₀ (analytic_first_action U V) (analytic_returnTest U V A B F hf)
  have hr : Tendsto R (𝓝 0) (𝓝 1) := ha₀ ▸ ha.continuousAt.tendsto
  have ht' : Tendsto T (𝓝 0) (𝓝 1) := ht₀ ▸ ht.continuousAt.tendsto
  filter_upwards [he,hr.eventually heL,ht'.eventually heK] with t he heL heK h
  obtain ⟨hm,h₁,h₂⟩ := he h
  refine ⟨(heL h).symm,?_⟩
  change (A (exp (K (T t)).val * exp (L (R t)).val * F (p t)),B (exp (K (T t)).val)) =
    (A (exp 0 * exp 0 * F 0),B (exp 0))
  rw [heL h,heK hm,exp_zero,hf₀,mul_one,mul_one]
  exact Prod.ext h₁ h₂

end
end ZilberPink.Coordinates.Jets
