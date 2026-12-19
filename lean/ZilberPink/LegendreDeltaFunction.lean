import ZilberPink.LegendreDeltaNormal
import Mathlib.Analysis.Complex.Liouville

/-!
# The normalized quotient is constant

Invariance under the involution interchanging 1 and ∞
bounds the entire function at infinity.
-/

namespace ZilberPink.Legendre.Delta.Expansion

open Function Set Filter
open scoped Topology
noncomputable section

variable (E : Expansion) {x : ℂ}

theorem normalized_T (h₀ : x ≠ 0) (h₁ : x ≠ 1) : E.normalized (T x) = E.normalized x := by
  have hn : T x ≠ 0 := div_ne_zero h₀ (sub_ne_zero.mpr h₁)
  have he : (1-T x) / (T x)^2 = (1-x) / x^2 := by
    unfold T
    field_simp [sub_ne_zero.mpr h₁]
    ring
  have hu (a b c : ℂ) : a * b^E.m / (c^E.m)^2 = a * (b / c^2)^E.m := by
    rw [div_pow,mul_div_assoc,pow_right_comm c]
  rw [E.normalized_off hn (T_ne_one h₁),E.normalized_off h₀ h₁,hu,hu,quotient_T h₀ h₁,he]

private theorem away (x : ℂ) : ∀ᶠ t in cocompact ℂ, t ≠ x := isCompact_singleton.compl_mem_cocompact

private theorem tendsto_T : Tendsto T (cocompact ℂ) (𝓝 1) := by
  have ht : Tendsto (fun x : ℂ => x⁻¹) (cocompact ℂ) (𝓝 0) :=
    Metric.cobounded_eq_cocompact (α := ℂ) ▸ tendsto_inv₀_cobounded
  have hu := ((tendsto_const_nhds (x := (1:ℂ))).sub ht).inv₀ (by simp)
  simp only [sub_zero,inv_one] at hu
  apply hu.congr'
  filter_upwards [away 0,away 1] with t ht he
  unfold T
  field_simp

theorem normalized_eq (x : ℂ) : E.normalized x = (E.a 0)⁻¹ := by
  have ht := (E.analytic_one.continuousAt.tendsto.comp tendsto_T).congr'
    (show E.normalized ∘ T =ᶠ[cocompact ℂ] E.normalized by
      filter_upwards [away 0,away 1] with t ht he
      exact E.normalized_T ht he)
  have ha : Differentiable ℂ E.normalized := fun t => (E.analytic_normalized t).differentiableAt
  simpa [normalized] using ha.apply_eq_of_tendsto_cocompact x ht

theorem coeff_cube : 4096 * (E.a 0)^3 = 1 := by
  have he := E.normalized_eq 0
  simp only [normalized,↓reduceIte] at he
  field_simp [E.ne] at he
  exact he

theorem quotient_eq (h₀ : x ≠ 0) (h₁ : x ≠ 1) :
    quotient x = (E.a 0)⁻¹ * (x^2 / (1-x))^E.m := by
  have he := E.normalized_eq x
  rw [E.normalized_off h₀ h₁,div_eq_iff (pow_ne_zero _ (pow_ne_zero _ h₀))] at he
  rw [div_pow,← mul_div_assoc,eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr h₁.symm)),pow_right_comm x]
  exact he

end
end ZilberPink.Legendre.Delta.Expansion
