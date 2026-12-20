import ZilberPink.MotionRestrictionLoops
import ZilberPink.MotionNormalizedIntegral
import ZilberPink.ConjugateBelyiLogs

/-!
# Moving disk omission before and after deleting ordinary points
-/

namespace ZilberPink.ScottMotion

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {Q P : Finset ℂ} {x y : punctured P}
    {V : Variation (model P) r} {A B : ℂ → Mat r}

open Energy.Characters LogDegree

namespace Restriction

variable (h : P ⊆ Q)

def realization (C : Realization V A) : Realization (V.pullback (inclusion_regular h)) A where
  C x := C.C (AffineLine.inclusion h x)
  det x := C.det (AffineLine.inclusion h x)
  equation x := C.equation (AffineLine.inclusion h x)
  overlap x := (inclusion_regular h).preimage_near (C.overlap (AffineLine.inclusion h x))

theorem logarithmic (C : Realization V A) (hA : LogarithmicEnds P A) : LogarithmicEnds Q A := by
  refine ⟨fun t _ => ?_,hA.infinite⟩
  by_cases ht : t ∈ P
  · exact hA.finite t ht
  exact LogFrameAt.of_analytic (C.analytic_connection ht)

include h in
theorem integral_iff (ha : ∀ σ : ArithmeticAut, AnalyticOnNhd ℂ (conjugate σ A) (punctured (P.image σ))) :
    IntegralSpectra Q A ↔ IntegralSpectra P A := by
  have hm (σ : ArithmeticAut) : P.image σ ⊆ Q.image σ := Finset.image_mono σ h
  constructor
  · intro H σ z
    let y := defaultMark (Q.image σ)
    rw [spectrumAt_change (ha σ) z (inc (hm σ) y),←spectrum (hm σ) (ha σ) y]
    exact H σ y
  intro H σ y
  rw [spectrum (hm σ) (ha σ) y]
  exact H σ (inc (hm σ) y)

theorem omitsDisks_iff (V : Variation (model P) r) (x : punctured P) (y : punctured Q) :
    OmitsDisks (V.pullback (inclusion_regular h)) y ↔ OmitsDisks V x := by
  let K := chosenModel V
  have ha (σ : ArithmeticAut) := analytic_image K.normalized σ
  have hb (σ : ArithmeticAut) : AnalyticOnNhd ℂ (conjugate σ K.coeff) (punctured (Q.image σ)) :=
    fun t ht => ha σ t (fun hp => ht (Finset.image_mono σ h hp))
  have he := K.normalized.fitted.logarithmicEnds
  rw [omitsDisks_iff_spectra (realization h K.realization) (logarithmic K.realization he) hb,
    omitsDisks_iff_spectra K.realization he ha,integral_iff h ha]

end Restriction
end
end ZilberPink.ScottMotion
