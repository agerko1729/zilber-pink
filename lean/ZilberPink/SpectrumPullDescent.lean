import ZilberPink.SpectrumPullIndex
import ZilberPink.SpectrumPullIntegral
import ZilberPink.MotionNormalizedUniversal

/-!
# Invariance of integral conjugate spectra under nonconstant regular maps
-/

namespace ZilberPink.ScottMotion

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open BoundaryFamily ConjugateReturn AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P Q : Finset ℂ} {A B : ℂ → Mat r} {g : ℂ → ℂ}

open Energy.Characters PlaneVariation LogDegree Equations.Filtered
variable {f : Space P → Space Q} (hf : (model P).RegularInCharts (model Q) f)
    {V : Variation (model Q) r} (x : punctured Q) (y : punctured P)

theorem omitsDisks_pullback_iff (hn : ∃ u v, f u ≠ f v) :
    OmitsDisks (V.pullback hf) y ↔ OmitsDisks V x := by
  refine ⟨fun h => ?_,omitsDisks_pullback hf y⟩
  obtain ⟨e,he⟩ := LineSubstitution.exists_of_regular hf
  have hf' : e.onModel = f := funext fun t => coord_injective (he t)
  have hd : ∃ u v, e.onModel u ≠ e.onModel v := by rwa [hf']
  apply CountableTraces.omitsDisks
  intro A d R hA g
  refine ⟨{t : ℂ | IsAlgebraic ℚ t},Algebraic.countable ℚ ℂ,?_⟩
  have hh := (omitsDisks_pullback_iff_spectra hf y R hA.fitted.logarithmicEnds (analytic_image hA) e he).mp h
  intro σ z E _ _ _
  let u : Space (P.image σ) := of _ (defaultMark (P.image σ)).property
  have hs (t) (ht : t ∈ spectrumAt (P.image σ) (planePoint u).val (conjugate σ (pull e.value A))) :
      IsAlgebraic ℚ t := by
    obtain ⟨m,rfl⟩ := hh σ (planePoint u) ht
    exact mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).intCast_mem m)
  apply spectrum_algebraic_of_dominant_pull (e.act σ) u (analytic_image hA σ) (e.conjugate_pull σ)
    (e.act_dense hd σ) hs z
  rw [←moved_spectrum R hA σ E]
  exact mem_range_self _

theorem integralSpectra_pullback_iff (hn : ∃ u v, f u ≠ f v)
    (R : Realization V A) (S : Realization (V.pullback hf) B)
    (hl : LogarithmicEnds Q A) (hm : LogarithmicEnds P B)
    (ha : ∀ σ : ArithmeticAut, AnalyticOnNhd ℂ (conjugate σ A) (punctured (Q.image σ)))
    (hb : ∀ σ : ArithmeticAut, AnalyticOnNhd ℂ (conjugate σ B) (punctured (P.image σ))) :
    IntegralSpectra P B ↔ IntegralSpectra Q A := by
  rw [←omitsDisks_iff_spectra (x:=defaultMark P) S hm hb,
    ←omitsDisks_iff_spectra (x:=defaultMark Q) R hl ha]
  exact omitsDisks_pullback_iff hf _ _ hn

include hf in
theorem OmissionTest.of_nonconstant (h : OmissionTest P) (hn : ∃ u v, f u ≠ f v) : OmissionTest Q :=
  (omissionTest_iff_all Q).mpr fun _ V =>
    (omitsDisks_pullback_iff hf (defaultMark Q) (defaultMark P) hn).mp (h.omits (V.pullback hf) _)

end
end ZilberPink.ScottMotion
