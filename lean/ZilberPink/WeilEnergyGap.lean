import ZilberPink.ZKWhole

/-!
# Reciprocal energy bound from the integral trace gap

At fixed rank a fourth power of a common budget for the number
of punctures and the logarithmic configuration height suffices.
-/

namespace ZilberPink.Coordinates.AffineLine

open Energy Cut PathCover Set

variable {P : Finset ℂ} {r : ℕ} {t : ℝ} (V : Variation (model P) r) (w : punctured P)
    (W : Cut.PuncturedLine (puncturedCover P w) P (PathCover.point w) t)
    (hp : V.data.p (whole (Space P)) ≠ 0)

theorem inverse_of_gap {q r : ℕ} {t E : ℝ}
    (hgap : logGap r ≤ witnessLength r * coefficient q t * Real.sqrt (16*E)) :
    E⁻¹ ≤ 16*(witnessLength r * coefficient q t / logGap r)^2 := by
  have hg := logGap_pos r
  have he : 0 < E := by
    by_contra! h
    have hh := hgap
    rw [Real.sqrt_eq_zero_of_nonpos (by linarith only [h]),mul_zero] at hh
    exact hg.not_ge hh
  have ht := pow_le_pow_left₀ hg.le (hgap) 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at ht
  rw [← one_div,div_pow,← mul_div_assoc,div_le_div_iff₀ he (by positivity)]
  linarith only [ht]

theorem exists_inverse_bound_of_gap (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} {t E K : ℝ}, 0 ≤ t →
      logGap r ≤ witnessLength r * coefficient q t * Real.sqrt (16*E) →
      1+(q:ℝ) ≤ K → t ≤ K → E⁻¹ ≤ C*K^4 := by
  let A := (witnessLength r : ℝ)*2000000000/logGap r
  refine ⟨16*A^2+1,by positivity,?_⟩
  intro q t E K hscale hgap hq ht
  have hk : 0 ≤ K := (by positivity : 0 ≤ 1+(q:ℝ)).trans hq
  have hc := coefficient_nonneg q hscale
  have hl := Real.log_le_sub_one_of_pos (show 0 < (q:ℝ)+1 by positivity)
  have h₁ : 1+t+Real.log ((q:ℝ)+1) ≤ 2*K := by linarith only [hl,hq,ht]
  have h₂ : coefficient q t ≤ 2000000000*K^2 := by
    have h₃ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) q)
    have h₄ := mul_le_mul_of_nonneg_right (show (q:ℝ) ≤ K by linarith only [hq]) hk
    unfold coefficient
    linarith only [h₃,h₄,sq_nonneg K]
  have hg := logGap_pos r
  have he : (witnessLength r : ℝ)*coefficient q t/logGap r ≤ A*K^2 := by
    unfold A
    rw [div_mul_eq_mul_div,mul_assoc]
    gcongr
  calc
    _ ≤ _ := inverse_of_gap hgap
    _ ≤ 16*(A*K^2)^2 := by gcongr
    _ ≤ _ := by nlinarith only [show 0 ≤ K^4 by positivity]

include W hp in
theorem wholeEnergy_inverse :
    (wholeEnergy V w)⁻¹ ≤ 16 * (witnessLength r * coefficient P.card t / logGap r)^2 :=
  inverse_of_gap (whole_period_gap V w W hp)

theorem exists_energy_inverse_bound (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P : Finset ℂ} (V : Variation (model P) r) (w : punctured P)
      {t : ℝ}, Cut.PuncturedLine (puncturedCover P w) P (PathCover.point w) t →
      V.data.p (whole (Space P)) ≠ 0 → ∀ {K : ℝ}, 1 + (P.card:ℝ) ≤ K → t ≤ K →
        (wholeEnergy V w)⁻¹ ≤ C*K^4 := by
  obtain ⟨C,hC,h⟩ := exists_inverse_bound_of_gap r
  exact ⟨C,hC,by
    intro P V w t W hp K hq ht
    exact h W.scale (whole_period_gap V w W hp) hq ht⟩

end ZilberPink.Coordinates.AffineLine
