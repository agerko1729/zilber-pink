import ZilberPink.YXConclusion
import ZilberPink.YFMarking

/-!
# Comparison with the integral over the whole punctured line

The class here consists of continuously differentiable
competitors with integrable density. Nonemptiness is needed
for the inequality about the real infimum.
-/

namespace ZilberPink.Energy.Cut

open Hermitian Arithmetic MeasureTheory Set

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    (X : FlatCover F Ω) (ρ τ : F →* Mat r) (P : Finset ℂ) (t : ℝ)

noncomputable def wholeValues : Set ℝ :=
  {e | ∃ M : FlatMetric X ρ, IntegrableOn M.baseDensity X.base ∧ M.total X.base / 16 = e}

variable {X ρ τ}

theorem wholeValues_eq [(matrixRep ρ).IsSemisimpleRepresentation]
    [(matrixRep τ).IsSemisimpleRepresentation] (he : ∀ a, (ρ a).trace = (τ a).trace) :
    wholeValues X ρ = wholeValues X τ := by
  have hs (σ : F →* Mat r) : wholeValues X σ =
      {e | ∃ f ∈ range (FlatMetric.baseDensity (X := X) (ρ := σ)),
        IntegrableOn f X.base ∧ (∫ x in X.base, f x) / 16 = e} := by
    ext e
    exact ⟨fun ⟨M, h, hm⟩ => ⟨_, mem_range_self M, h, hm⟩, fun ⟨_, ⟨M, rfl⟩, h, hm⟩ => ⟨M, h, hm⟩⟩
  rw [hs, hs, densities_eq he]

theorem compactEnergy_eq [(matrixRep ρ).IsSemisimpleRepresentation]
    [(matrixRep τ).IsSemisimpleRepresentation] (he : ∀ a, (ρ a).trace = (τ a).trace) :
    compactEnergy X ρ P t = compactEnergy X τ P t := by
  let U := core P (sizeScale P.card t) (gapScale P.card t)
  have hs (σ : F →* Mat r) : compactEnergy X σ P t =
      sInf ((fun f : ℂ → ℝ => ∫ x in U, f x) '' range (FlatMetric.baseDensity (X := X) (ρ := σ))) := by
    rw [← range_comp, ← image_univ]
    rfl
  rw [hs, hs, densities_eq he]

variable {P t} {p : Ω}

theorem compactEnergy_le (M : FlatMetric X ρ) :
    compactEnergy X ρ P t ≤ M.total (core P (sizeScale P.card t) (gapScale P.card t)) := by
  unfold compactEnergy infEnergy
  refine csInf_le ?_ ⟨M, mem_univ _, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨N, _, rfl⟩
  exact integral_nonneg N.baseDensity_nonneg

theorem PuncturedLine.compact_le_whole (H : PuncturedLine X P p t) (h : (wholeValues X ρ).Nonempty) :
    compactEnergy X ρ P t / 16 ≤ sInf (wholeValues X ρ) := by
  apply le_csInf h
  rintro _ ⟨M, hi, rfl⟩
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (compactEnergy_le M).trans (setIntegral_mono_set hi
    (Filter.Eventually.of_forall M.baseDensity_nonneg) (Filter.Eventually.of_forall ?_))
  rw [H.base]
  exact core_avoids (gapScale_pos _ _)

end ZilberPink.Energy.Cut
