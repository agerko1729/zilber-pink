import ZilberPink.YPLine
import ZilberPink.YPMonodromy
import ZilberPink.YPTrace
import ZilberPink.YFZero
import ZilberPink.MLSmooth
import ZilberPink.NFFinite

/-!
# Zero energy and period rank on the punctured line

The fundamental group acts through the actual lattice
transport of the variation. Positive period rank gives
a quantitative lower bound for its compact energy.
-/

namespace ZilberPink.Coordinates.Variation

open Set PathCover Energy.Cut

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {Y : Type*} [TopologicalSpace Y] (e : Y ≃ₜ M.Points) (z : Y)

include hs

theorem loopMatrices_separates : Arithmetic.TraceSeparates (V.loopMatrices e z) := by
  intro A ha ht
  rw [V.loopMatrices_range] at ha
  refine V.monodromy_trace_separates hs _ ha fun g hg => ?_
  have he : g.l ∈ range (V.loopMatrices e z) := by rw [V.loopMatrices_range]; exact ⟨g,hg,rfl⟩
  obtain ⟨a,ha'⟩ := he
  rw [← ha']
  exact ht a

theorem loopMatrices_finite_iff_period :
    (range (V.loopMatrices e z)).Finite ↔ V.data.p (whole X) = 0 :=
  (V.loopMatrices_finite_iff e z).trans (V.period_zero_iff_finite_monodromy_smooth hs _).symm

variable {P : Finset ℂ} (f : punctured P ≃ₜ M.Points) {w : punctured P} {t : ℝ}
    (H : PuncturedLine (puncturedCover P w) P (PathCover.point w) t)

include H

theorem compactEnergy_zero_iff_period :
    compactEnergy (puncturedCover P w) (V.loopMatrices f w) P t = 0 ↔ V.data.p (whole X) = 0 := by
  rw [← V.loopMatrices_finite_iff_period hs f w]
  constructor
  · intro he
    by_contra hi
    obtain ⟨χ,hχ⟩ := V.loopMatrices_integral_trace f w
    exact (H.energy_pos _ χ hi (V.loopMatrices_separates hs f w) hχ).ne' he
  exact fun hf => (H.zero_of_finite _ hf).1

theorem period_energy_gap (hp : V.data.p (whole X) ≠ 0) :
    logGap r ≤ Energy.witnessLength r * coefficient P.card t *
      Real.sqrt (compactEnergy (puncturedCover P w) (V.loopMatrices f w) P t) := by
  obtain ⟨χ,hχ⟩ := V.loopMatrices_integral_trace f w
  exact H.energy_gap _ χ (mt (V.loopMatrices_finite_iff_period hs f w).mp hp)
    (V.loopMatrices_separates hs f w) hχ

theorem wholeValues_zero_iff_period :
    (wholeValues (puncturedCover P w) (V.loopMatrices f w)).Nonempty ∧
      sInf (wholeValues (puncturedCover P w) (V.loopMatrices f w)) = 0 ↔ V.data.p (whole X) = 0 := by
  constructor
  · rintro ⟨he,hz⟩
    apply (V.compactEnergy_zero_iff_period hs f H).mp
    linarith only [H.compact_le_whole he,H.energy_nonneg (V.loopMatrices f w),hz]
  intro hp
  obtain ⟨he,hz⟩ := H.zero_of_finite _ ((V.loopMatrices_finite_iff_period hs f w).mpr hp)
  refine ⟨⟨0,hz⟩,le_antisymm (csInf_le ?_ hz) ?_⟩
  · refine ⟨0,?_⟩
    rintro _ ⟨M,_,rfl⟩
    exact div_nonneg (MeasureTheory.integral_nonneg M.baseDensity_nonneg) (by norm_num)
  simpa only [he,zero_div] using H.compact_le_whole ⟨0,hz⟩

end ZilberPink.Coordinates.Variation

namespace ZilberPink.Coordinates.AffineLine

open PathCover Energy.Cut

variable {P : Finset ℂ} {r : ℕ} (V : Variation (model P) r) (w : punctured P)

noncomputable def energy (t : ℝ) : ℝ :=
  compactEnergy (puncturedCover P w) (V.loopMatrices (classicalLine P) w) P t

variable (hn : P.Nonempty) {t : ℝ} (ht : 0 ≤ t)
    (hs : ∀ z ∈ insert w.val P, ‖z‖ ≤ Real.exp t)
    (hg : ∀ z ∈ insert w.val P, ∀ u ∈ insert w.val P, z ≠ u → Real.exp (-t) ≤ dist z u)

include hn ht hs hg

theorem energy_zero_iff_period : energy V w t = 0 ↔ V.data.p (whole (Space P)) = 0 :=
  V.compactEnergy_zero_iff_period (smooth P) (classicalLine P) (punctured_line P w hn ht hs hg)

theorem period_energy_gap (hp : V.data.p (whole (Space P)) ≠ 0) :
    logGap r ≤ Energy.witnessLength r * coefficient P.card t * Real.sqrt (energy V w t) :=
  V.period_energy_gap (smooth P) (classicalLine P) (punctured_line P w hn ht hs hg) hp

end ZilberPink.Coordinates.AffineLine
