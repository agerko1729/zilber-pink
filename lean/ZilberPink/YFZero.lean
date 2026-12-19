import ZilberPink.YFPositive
import ZilberPink.YFInvariant
import ZilberPink.YFWhole

/-!
# Zero energy and finite image
-/

namespace ZilberPink.Energy.Cut

open Hermitian Arithmetic MeasureTheory Set

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {P : Finset ℂ} {t : ℝ} {p : Ω}
    (H : PuncturedLine X P p t) (ρ : F →* Mat r)

include H

theorem PuncturedLine.zero_of_finite (hf : (range ρ).Finite) :
    compactEnergy X ρ P t = 0 ∧ 0 ∈ wholeValues X ρ := by
  obtain ⟨M, hm⟩ := exists_zero_density (X := X) hf
  have hz (U : Set ℂ) : M.total U = 0 := by simp [FlatMetric.total, hm]
  exact ⟨le_antisymm ((compactEnergy_le M).trans_eq (hz _)) (H.energy_nonneg ρ),
    M, by rw [hm]; exact integrableOn_zero, by rw [hz, zero_div]⟩

variable [PreconnectedSpace Ω] [(matrixRep ρ).IsSemisimpleRepresentation]
    (χ : F → ℤ) (hc : ∀ a, (ρ a).trace = (χ a : ℂ))

include hc

theorem PuncturedLine.zero_iff_finite : compactEnergy X ρ P t = 0 ↔ (range ρ).Finite := by
  refine ⟨fun he => ?_, fun hf => (H.zero_of_finite ρ hf).1⟩
  by_contra hi
  have ht : TraceSeparates ρ := fun _ hx hz => matrix_trace_separates ρ hx hz
  exact (H.energy_pos ρ χ hi ht hc).ne' he

theorem PuncturedLine.whole_zero_iff_finite :
    (wholeValues X ρ).Nonempty ∧ sInf (wholeValues X ρ) = 0 ↔ (range ρ).Finite := by
  constructor
  · rintro ⟨he, hz⟩
    apply (H.zero_iff_finite ρ χ hc).mp
    linarith only [H.compact_le_whole he, H.energy_nonneg ρ, hz]
  intro h
  obtain ⟨he, hz⟩ := H.zero_of_finite ρ h
  refine ⟨⟨0, hz⟩, le_antisymm (csInf_le ?_ hz) ?_⟩
  · refine ⟨0, ?_⟩
    rintro _ ⟨M, _, rfl⟩
    exact div_nonneg (integral_nonneg M.baseDensity_nonneg) (by norm_num)
  simpa only [he, zero_div] using H.compact_le_whole ⟨0, hz⟩

end ZilberPink.Energy.Cut
