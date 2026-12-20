import ZilberPink.SpectrumPullRegular
import ZilberPink.SpectrumPullEnds
import ZilberPink.SpectrumPullReturns

/-!
# Integral conjugate traces under pullback of the equation and variation
-/

namespace ZilberPink.ScottMotion

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open BoundaryFamily ConjugateReturn AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P Q : Finset ℂ} {A B : ℂ → Mat r} {g : ℂ → ℂ}

open Energy.Characters PlaneVariation LogDegree Equations.Filtered
variable {f : Space P → Space Q} (hf : (model P).RegularInCharts (model Q) f)
    {V : Variation (model Q) r} {x : punctured Q} (y : punctured P)

theorem analytic_conjugate_pull (e : LineSubstitution P Q) (σ : ArithmeticAut)
    (ha : AnalyticOnNhd ℂ (conjugate σ A) (punctured (Q.image σ))) :
    AnalyticOnNhd ℂ (conjugate σ (pull e.value A)) (punctured (P.image σ)) := by
  intro z hz
  exact (analytic_pull (e.act σ).analytic (e.act σ).maps ha z hz).congr
    (((isOpen_punctured _).eventually_mem hz).mono fun _ h => (e.conjugate_pull σ h).symm)

theorem IntegralSpectra.pull (h : IntegralSpectra Q A) (e : LineSubstitution P Q)
    (ha : ∀ σ : ArithmeticAut, AnalyticOnNhd ℂ (conjugate σ A) (punctured (Q.image σ))) :
    IntegralSpectra P (BoundaryFamily.pull e.value A) := by
  intro σ z
  exact (spectrumAt_subset_of_pull (e.act σ).analytic (e.act σ).maps (ha σ)
    (e.conjugate_pull σ) z.val).trans (h σ ⟨_,(e.act σ).maps z.property⟩)

theorem omitsDisks_pullback_iff_spectra (C : Realization V A) (hl : LogarithmicEnds Q A)
    (ha : ∀ σ : ArithmeticAut, AnalyticOnNhd ℂ (conjugate σ A) (punctured (Q.image σ)))
    (e : LineSubstitution P Q) (he : ∀ z, e.value (coord z) = coord (f z)) :
    OmitsDisks (V.pullback hf) y ↔ IntegralSpectra P (pull e.value A) := by
  let D := C.pullLine hf he (fun t ht => (e.analytic t ht).differentiableAt)
  have hd := hl.meromorphic_pull (fun _ ht => C.analytic_connection ht) e.analytic
    (fun p _ => e.meromorphic p) e.at_infinity
  exact omitsDisks_iff_spectra D hd (fun σ => analytic_conjugate_pull e σ (ha σ))

theorem omitsDisks_pullback (h : OmitsDisks V x) : OmitsDisks (V.pullback hf) y := by
  let K := chosenModel V
  have ha := analytic_image K.normalized
  have hl := K.normalized.fitted.logarithmicEnds
  obtain ⟨e,he⟩ := LineSubstitution.exists_of_regular hf
  exact (omitsDisks_pullback_iff_spectra hf y K.realization hl ha e he).mpr
    (((omitsDisks_iff_spectra K.realization hl ha).mp h).pull e ha)

end
end ZilberPink.ScottMotion
