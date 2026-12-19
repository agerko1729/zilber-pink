import ZilberPink.ParameterIntegral
import ZilberPink.ParameterField
import ZilberPink.ParameterEquation
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Degree, denominator and embedding bounds for individual roots
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Polynomial Separation
namespace Equation

/-- Dyadic field-height data for a monic polynomial. -/
structure MonicData (L : CoeffField) (d h : ℕ) (p : Polynomial L) : Prop where
  monic : p.Monic
  degree : p.natDegree ≤ d
  denominator : ∃ N : ℕ, 0 < N ∧ N ≤ 2^h ∧ ∀ i, IsIntegral ℤ ((N:L)*p.coeff i)
  upper : ∀ i (σ : L →+* ℂ), ‖σ (p.coeff i)‖ ≤ (2:ℝ)^h

variable {L : CoeffField} [NumberField L] {d h : ℕ} {p : Polynomial L} (b : MonicData L d h p)

include b

omit [NumberField L] in
theorem MonicData.root_bound (σ : L →+* ℂ) {z : ℂ} (hz : p.eval₂ σ z = 0) :
    ‖z‖ ≤ (2:ℝ)^(2*d+h) := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hh : Real.exp ((h:ℝ)*Real.log 2) = (2:ℝ)^h := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rw [eval₂_eq_sum_range] at hz
  have h₀ : Real.exp (-(0:ℝ)) ≤ ‖σ (p.coeff p.natDegree)‖ := by simp [b.monic.leadingCoeff]
  have he := root_estimate (fun i => σ (p.coeff i)) p.natDegree (show 0 ≤ (h:ℝ)*Real.log 2 by positivity)
    le_rfl (fun i _ => (b.upper i σ).trans hh.ge) h₀ hz
  refine he.trans ?_
  rw [add_zero,Real.exp_add,hh,pow_add,pow_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc
    _ ≤ Real.exp (d:ℝ) := Real.exp_le_exp.mpr (Nat.cast_le.mpr b.degree)
    _ = Real.exp 1 ^ d := by rw [← Real.exp_nat_mul,mul_one]
    _ ≤ _ := by gcongr; linarith only [Real.exp_one_lt_three]

theorem MonicData.root {z : ℂ} (hz : p.eval₂ (algebraMap L ℂ) z = 0) :
    Clearing (Module.finrank ℚ L * d) (2*d+h) z := by
  obtain ⟨J,hJ,hL,hz',hj⟩ := field_of_root b.monic hz
  letI := hJ
  let φ := (IntermediateField.inclusion hL).toRingHom
  let v : J := ⟨z,hz'⟩
  let f := p.map φ
  have he : f.eval v = 0 := by
    apply (algebraMap J ℂ).injective
    rw [map_zero,← eval₂_at_apply,show f = p.map φ from rfl,eval₂_map]
    exact hz
  obtain ⟨N,hn,hN,hi⟩ := b.denominator
  refine ⟨J,hJ,N,hj.trans (Nat.mul_le_mul_left _ b.degree),hn,
    hN.trans (Nat.pow_le_pow_right (by decide) (by omega)),v,rfl,?_,fun σ => ?_⟩
  · refine clear_root (b.monic.map φ) N (fun i => ?_) he
    rw [coeff_map,← map_natCast φ,← map_mul]
    exact map_isIntegral_int φ (hi i)
  apply b.root_bound (σ.comp φ)
  rw [← eval₂_map,eval₂_at_apply,he,map_zero]

end Equation

end
end ZilberPink.Energy.Characters
