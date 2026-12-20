import ZilberPink.MotionNormalizedSpectrum
import ZilberPink.MotionSpectrumCriterion
import ZilberPink.MotionSitesAdjoints

/-!
# Testing all conjugate spectra in any one logarithmic realization
-/

namespace ZilberPink.ScottMotion

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {Q P : Finset ℂ} {x y : punctured P}
    {V : Variation (model P) r} {A B : ℂ → Mat r}

open Energy.Characters LogDegree

/-- The ordinary unframed return spectra are integral at every mark
of every conjugate equation. No slide of labeled points is required. -/
def IntegralSpectra (P : Finset ℂ) (A : ℂ → Mat r) : Prop :=
  ∀ (σ : ArithmeticAut) (y : punctured (P.image σ)),
    spectrumAt (P.image σ) y.val (conjugate σ A) ⊆ range (fun t : ℤ => (t:ℂ))

theorem omitsDisks_iff_spectra (C : Realization V A) (hA : LogarithmicEnds P A)
    (ha : ∀ σ : ArithmeticAut, AnalyticOnNhd ℂ (conjugate σ A) (punctured (P.image σ))) :
    OmitsDisks V x ↔ IntegralSpectra P A := by
  constructor
  · intro h σ y
    let u := defaultMark P
    have hu := defaultMark_algebraic P
    obtain ⟨B,d,D,hn,he⟩ := exists_spectrum_presentation hu ((omitsDisks_change h u).aligns hu)
    have hv : u.val ∉ P.image σ := by
      rintro hh
      obtain ⟨z,hz,ht⟩ := Finset.mem_image.mp hh
      exact u.property (σ.injective (ht.trans (σ.fix hu).symm) ▸ hz)
    rw [conjugate_spectrum_eq C D hA hn.fitted.logarithmicEnds σ (ha σ) (analytic_image hn σ) y,
      spectrumAt_change (analytic_image hn σ) y ⟨u.val,hv⟩,he σ]
    exact bettiSpectrum_integral V u
  intro h
  have ht : IntegralMotion V x := by
    rintro B d D hn γ z ⟨σ,y,e,_,_,_,rfl⟩
    apply h σ y
    rw [conjugate_spectrum_eq C D hA hn.fitted.logarithmicEnds σ (ha σ) (analytic_image hn σ) y,
      ←moved_spectrum D hn σ e]
    exact mem_range_self _
  exact ht.countable.omitsDisks

end
end ZilberPink.ScottMotion
