import ZilberPink.CycloExtra
import ZilberPink.CycloScaled
import Mathlib.Analysis.Polynomial.MahlerMeasure

/-!
# Uniform bounds on all conjugates of specialized monic factors
-/

namespace ZilberPink.CycloSpecialization

open Polynomial
noncomputable section
open scoped NumberField

variable {E : CoeffField} [NumberField E]

private theorem bounded_eval (f : Polynomial E) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (σ : ℂ ≃+* ℂ) (ζ : ℂ), ‖σ ζ‖ = 1 → ‖σ (f.eval₂ (algebraMap E ℂ) ζ)‖ ≤ A := by
  choose A hA h using fun i => exists_house (f.coeff i)
  let S := Finset.range (f.natDegree+1)
  refine ⟨∑ i ∈ S, A i,Finset.sum_nonneg fun i _ => zero_le_one.trans (hA i),fun σ ζ hζ => ?_⟩
  rw [eval₂_eq_sum_range,map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_mul,map_pow,norm_mul,norm_pow,hζ,one_pow,mul_one]
  exact h i σ

theorem bounded_mahler (F : Polynomial (Polynomial E)) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (σ : ℂ ≃+* ℂ) (ζ : ℂ), ‖σ ζ‖ = 1 → ((atValue F ζ).map σ.toRingHom).mahlerMeasure ≤ A := by
  choose A hA h using fun i => bounded_eval (F.coeff i)
  let S := Finset.range (F.natDegree+1)
  refine ⟨∑ i ∈ S, A i,Finset.sum_nonneg (fun i _ => hA i),fun σ ζ hζ => ?_⟩
  let q := (atValue F ζ).map σ.toRingHom
  have hd : q.natDegree < F.natDegree+1 := Nat.lt_succ_of_le (natDegree_map_le.trans natDegree_map_le)
  calc
    _ ≤ q.sum (fun _ a => ‖a‖) := mahlerMeasure_le_sum_norm_coeff _
    _ = ∑ i ∈ S, ‖q.coeff i‖ := sum_over_range' _ (by simp) _ hd
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      rw [show q = (atValue F ζ).map σ.toRingHom from rfl,atValue,coeff_map,coeff_map]
      exact h i σ ζ hζ

theorem bounded_factors (F : Polynomial (Polynomial E)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {p : ℕ} {ζ : ℂ}, Nat.Prime p → IsPrimitiveRoot ζ p →
      ∀ {g h : Polynomial ℂ}, g.Monic → h.Monic → g*h = atValue F ζ →
        ∀ i (σ : ℂ ≃+* ℂ), ‖σ (g.coeff i)‖ ≤ A := by
  obtain ⟨A,hA,h⟩ := bounded_mahler F
  refine ⟨(2:ℝ)^F.natDegree*A,by positivity,?_⟩
  intro p ζ hp hζ g f hg hf he i σ
  have hζ' : ‖σ ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow,hζ.pow_eq_one,map_one]) hp.ne_zero
  let τ := σ.toRingHom
  have hd : g.natDegree ≤ F.natDegree := calc
    _ ≤ (g*f).natDegree := by rw [natDegree_mul hg.ne_zero hf.ne_zero]; omega
    _ ≤ _ := by rw [he]; exact natDegree_map_le
  have h₁ : 1 ≤ (f.map τ).mahlerMeasure := one_le_mahlerMeasure_of_one_le_norm_leadingCoeff
    (by rw [hf.map τ,norm_one])
  have hh := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i (g.map τ) (f.map τ) h₁
  rw [coeff_map,← Polynomial.map_mul,he,hg.natDegree_map τ] at hh
  have h₂ : (g.natDegree.choose i:ℝ) ≤ (2:ℝ)^F.natDegree := by
    exact_mod_cast (Nat.choose_le_two_pow g.natDegree i).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hd)
  exact hh.trans (mul_le_mul h₂ (h σ ζ hζ') (mahlerMeasure_nonneg _) (by positivity))

end
end ZilberPink.CycloSpecialization
