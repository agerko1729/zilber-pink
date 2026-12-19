import ZilberPink.ZKPuncture
import ZilberPink.ZCFiniteEnergy
import ZilberPink.YPVariation

/-!
# Finite energy for the integral variation itself
-/

namespace ZilberPink.Coordinates.AffineLine

open Energy.Hermitian PathCover Energy.Cut Set MeasureTheory

variable {P : Finset ℂ} {d : ℕ} (V : Variation (model P) d) (w : punctured P)

theorem quasiUnipotent_ends {t : ℝ} (H : Energy.Cut.PuncturedLine (puncturedCover P w) P (PathCover.point w) t) :
    QuasiUnipotentEnds (puncturedCover P w) (V.loopMatrices (classicalLine P) w) P t := by
  constructor
  · intro p hp
    let R := gapScale P.card t
    have hr : 0 < R := gapScale_pos _ _
    have hU : finiteEnd p R ⊆ punctured P := H.inside_outer (some ⟨p, hp⟩)
    obtain ⟨D, h⟩ := exists_finiteEndSheets (X := puncturedCover P w) hr hU
    have ha := h (R / 2) (half_pos hr) (half_lt_self hr)
    exact ⟨R/2, D.a, half_pos hr, half_lt_self hr, ha,
      V.peripheral_of_growth _ _ _ (finiteEnd_power_bound V w hU (half_pos hr) (half_lt_self hr) ha)⟩
  let R := 2 * sizeScale P.card t
  have hr : 0 < R := mul_pos (by norm_num) (sizeScale_pos _ _)
  have hU : infinityEnd R ⊆ punctured P := H.inside_outer none
  obtain ⟨D, h⟩ := exists_infinityEndSheets (X := puncturedCover P w) hr hU
  have ha := h (R + 1) (lt_add_one _)
  exact ⟨R+1, D.a, lt_add_one _, ha,
    V.peripheral_of_growth _ _ _ (infinityEnd_power_bound V w hU hr (lt_add_one _) ha)⟩

theorem finite_energy (hn : P.Nonempty) :
    ∃ M : FlatMetric (puncturedCover P w) (V.loopMatrices (classicalLine P) w),
      IntegrableOn M.baseDensity (punctured P) := by
  obtain ⟨t, ht⟩ := punctured_scale P w hn
  exact ht.finite_energy (quasiUnipotent_ends V w ht)

noncomputable def wholeEnergy :=
  sInf (wholeValues (puncturedCover P w) (V.loopMatrices (classicalLine P) w))

theorem whole_nonempty (hn : P.Nonempty) :
    (wholeValues (puncturedCover P w) (V.loopMatrices (classicalLine P) w)).Nonempty := by
  obtain ⟨M, hM⟩ := finite_energy V w hn
  exact ⟨_, M, hM, rfl⟩

theorem wholeEnergy_zero_iff (hn : P.Nonempty) :
    wholeEnergy V w = 0 ↔ V.data.p (whole (Space P)) = 0 := by
  obtain ⟨t, ht⟩ := punctured_scale P w hn
  rw [← V.wholeValues_zero_iff_period (smooth P) (classicalLine P) ht]
  exact ⟨fun he => ⟨whole_nonempty V w hn, he⟩, And.right⟩

end ZilberPink.Coordinates.AffineLine
