import ZilberPink.WeilEnergyLine
import ZilberPink.WeilEnergyArea
import ZilberPink.WeilEnergyGap

/-!
# A rank-uniform bound for both energy scales

The upper bound needs no separation between the punctures.
Only the reciprocal bound uses the marked configuration height.
-/

namespace ZilberPink.Coordinates.AffineLine

open Energy PathCover MeasureTheory

theorem exists_wholeEnergy_bound (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P : Finset ℂ} (V : Variation (model P) r) (w : punctured P),
      IntegrableOn (weilMetric V w).baseDensity (punctured P) ∧
      0 ≤ wholeEnergy V w ∧ wholeEnergy V w ≤ C*(P.card : ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := Variation.exists_weilMetric_area_bound r
  refine ⟨C/16,by positivity,?_⟩
  intro P V w
  obtain ⟨hi,he⟩ := h V (weilMarking w) P rfl
  have hh : (weilMetric V w).total (punctured P) / 16 ∈
      Cut.wholeValues (puncturedCover P w) (V.loopMatrices (classicalLine P) w) := ⟨_,hi,rfl⟩
  refine ⟨hi,Cut.wholeEnergy_nonneg ⟨_,hh⟩,(Cut.wholeEnergy_le hh).trans ?_⟩
  change (weilMetric V w).total (punctured P) ≤ _ at he
  linarith only [he]

theorem exists_wholeEnergy_budget (r : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ {P : Finset ℂ} (V : Variation (model P) r) (w : punctured P)
      {t : ℝ}, Cut.PuncturedLine (puncturedCover P w) P (PathCover.point w) t →
      V.data.p (whole (Space P)) ≠ 0 → ∀ {K : ℝ}, 1 + (P.card:ℝ) ≤ K → t ≤ K →
        1 + 4*wholeEnergy V w ≤ N*K^4 ∧ (wholeEnergy V w)⁻¹ ≤ N*K^4 := by
  obtain ⟨A,hA,ha⟩ := exists_wholeEnergy_bound r
  obtain ⟨B,hB,hb⟩ := exists_energy_inverse_bound r
  obtain ⟨N,hN⟩ := exists_nat_gt (1+4*A+B)
  have hpos : 0 < N := by exact_mod_cast (show 0 < (N:ℝ) by linarith only [hN,hA,hB])
  refine ⟨N,hpos,?_⟩
  intro P V w t W hp K hq ht
  have hk : 1 ≤ K := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hq
  have hn : 0 ≤ K^4 := by positivity
  have hu : (P.card:ℝ)^2 ≤ K^4 := (pow_le_pow_left₀ (by positivity)
    (show (P.card:ℝ) ≤ K by linarith only [hq]) 2).trans (pow_le_pow_right₀ hk (by norm_num))
  have he := (ha V w).2.2.trans (mul_le_mul_of_nonneg_left hu hA.le)
  constructor
  · linarith only [he,one_le_pow₀ hk (n := 4),
      mul_le_mul_of_nonneg_right (show 1+4*A ≤ (N:ℝ) by linarith only [hN,hB]) hn]
  exact (hb V w W hp hq ht).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hN,hA]) hn)

end ZilberPink.Coordinates.AffineLine
