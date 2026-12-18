import ZilberPink.CoefficientHeight
import ZilberPink.HeightDenominator
import ZilberPink.HeightEmbedding
import ZilberPink.HeightIntegral

/-!
# Northcott bounds uniform in the number field

We bound both the field degree and the logarithmic height. Mathlib's
multiplicative height on a number field is not divided by its degree.
We give bounds first in those units, then in normalized logarithmic
units with base two. The field and its embedding may vary.
-/

namespace ZilberPink.HeightBox

open Height

variable {K : Type} [Field K] [NumberField K] {x : K} {d h : ℕ}

theorem mem_scalars_of_height (σ : K →+* ℂ) (hd : Module.finrank ℚ K ≤ d)
    (hh : mulHeight₁ x ≤ (2 : ℝ) ^ h) : σ x ∈ scalars (d + (2 * h) * d) := by
  obtain ⟨N, hN, hsize, hI⟩ := ProjectiveHeight.exists_denominator x
  apply mem_scalars_of_numberField hN hI hd _ (fun τ => norm_embedding_scaled_le τ hsize hh) σ
  exact (hsize.trans hh).trans (pow_le_pow_right₀ (by norm_num) (by omega))

/-- A single finite set works for all embedded fields of degree at most d. -/
theorem finite_of_height (d h : ℕ) :
    {z : ℂ | ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (x : K),
      Module.finrank ℚ K ≤ d ∧ mulHeight₁ x ≤ (2 : ℝ) ^ h ∧ σ x = z}.Finite := by
  apply (scalars_finite (d + (2 * h) * d)).subset
  rintro z ⟨L, hL, hF, σ, x, hd, hh, rfl⟩
  letI := hL
  letI := hF
  exact mem_scalars_of_height σ hd hh

end ZilberPink.HeightBox

namespace ZilberPink.Chow

open Height MvPolynomial

variable {P K : Type} [Field K] [NumberField K] (T : Presentation P) {i d h D : ℕ}

/-- A bound on the size of the incidence description. -/
theorem bounded_of_height (σ : K →+* ℂ) (q : MvPolynomial (Fin i × Fin T.n) K)
    (hi : i ∈ Set.Icc 1 T.n) (hd : Module.finrank ℚ K ≤ d)
    (hD : q.totalDegree ≤ D) (hh : mulHeight (coefficients q) ≤ (2 : ℝ) ^ h) :
    decode T i (map σ q) ∈ bounded T (max D (d + (2 * h) * d)) := by
  classical
  apply Set.mem_iUnion₂.mpr
  refine ⟨i, hi, ?_⟩
  by_cases hz : q = 0
  · subst q
    rw [map_zero]
    refine ⟨0, ⟨by simp, fun _ => ?_⟩, rfl⟩
    rw [coeff_zero]
    have h₀ : mulHeight₁ (0 : K) ≤ (2 : ℝ) ^ h := by
      rw [mulHeight₁_zero]
      exact one_le_pow₀ (by norm_num)
    apply HeightBox.scalars_mono (le_max_right _ _)
    simpa only [map_zero] using HeightBox.mem_scalars_of_height σ hd h₀
  · obtain ⟨e, he⟩ := support_nonempty.mpr hz
    let j : ↥q.support := ⟨e, he⟩
    refine ⟨normalize σ q j, ⟨?_, ?_⟩, decode_normalize T i σ q j⟩
    · exact (degree_normalize σ q j).trans (hD.trans (le_max_left _ _))
    · intro b
      rw [coeff_normalize]
      exact HeightBox.scalars_mono (le_max_right _ _)
        (HeightBox.mem_scalars_of_height σ hd ((height_ratio q j b).trans hh))

/-- Bound on the base-two logarithmic height per field degree. -/
theorem bounded_of_logHeight (σ : K →+* ℂ) (q : MvPolynomial (Fin i × Fin T.n) K)
    (hi : i ∈ Set.Icc 1 T.n) (hd : Module.finrank ℚ K ≤ d) (hD : q.totalDegree ≤ D)
    (hh : logHeight (coefficients q) ≤ (h : ℝ) * Module.finrank ℚ K * Real.log 2) :
    decode T i (map σ q) ∈ bounded T (max D (d + (2 * (h * d)) * d)) := by
  apply bounded_of_height T σ q hi hd hD
  apply (Real.log_le_log_iff (Height.mulHeight_pos _) (by positivity)).mp
  rw [Real.log_pow, Nat.cast_mul, ← logHeight_eq_log_mulHeight]
  refine hh.trans ?_
  gcongr

end ZilberPink.Chow
