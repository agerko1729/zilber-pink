import ZilberPink.ZKLine
import ZilberPink.ZKPlane

/-!
# The whole-line infimum for a variation

The admissible class consists of equivariant continuously
differentiable metrics with integrable density. It is always
nonempty for the loop representation of the variation.
-/

namespace ZilberPink.Coordinates.AffineLine

open PathCover Energy.Cut

variable {P : Finset ℂ} {r : ℕ} (V : Variation (model P) r) (w : punctured P)

theorem whole_energy_nonempty :
    (wholeValues (puncturedCover P w) (V.loopMatrices (classicalLine P) w)).Nonempty := by
  rcases P.eq_empty_or_nonempty with he | hn
  · subst P
    exact ⟨0, zero_mem_empty V w⟩
  exact whole_nonempty V w hn

theorem whole_nonneg : 0 ≤ wholeEnergy V w := by
  apply le_csInf (whole_energy_nonempty V w)
  rintro _ ⟨M, _, rfl⟩
  exact div_nonneg (MeasureTheory.integral_nonneg M.baseDensity_nonneg) (by norm_num)

theorem whole_zero_iff_period :
    wholeEnergy V w = 0 ↔ V.data.p (whole (Space P)) = 0 := by
  rcases P.eq_empty_or_nonempty with he | hn
  · subst P
    refine ⟨fun _ => period_zero_empty V, fun _ => le_antisymm ?_ (whole_nonneg V w)⟩
    refine csInf_le ?_ (zero_mem_empty V w)
    refine ⟨0, ?_⟩
    rintro _ ⟨M, _, rfl⟩
    exact div_nonneg (MeasureTheory.integral_nonneg M.baseDensity_nonneg) (by norm_num)
  exact wholeEnergy_zero_iff V w hn

theorem whole_positive_iff_period :
    0 < wholeEnergy V w ↔ 0 < V.data.p (whole (Space P)) := by
  rw [lt_iff_le_and_ne, and_iff_right (whole_nonneg V w), ne_comm, ne_eq,
    whole_zero_iff_period]
  have hp : 0 ≤ V.data.p (whole (Space P)) := Int.natCast_nonneg _
  omega

theorem whole_period_gap {t : ℝ} (H : PuncturedLine (puncturedCover P w) P (PathCover.point w) t)
    (hp : V.data.p (whole (Space P)) ≠ 0) :
    logGap r ≤ Energy.witnessLength r * coefficient P.card t * Real.sqrt (16 * wholeEnergy V w) := by
  have ha := V.period_energy_gap (smooth P) (classicalLine P) H hp
  have hb := H.compact_le_whole (whole_energy_nonempty V w)
  change energy V w t / 16 ≤ wholeEnergy V w at hb
  have hc : energy V w t ≤ 16 * wholeEnergy V w := by linarith only [hb]
  exact ha.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc)
    (mul_nonneg (Nat.cast_nonneg _) (coefficient_nonneg P.card H.scale)))

end ZilberPink.Coordinates.AffineLine
