import ZilberPink.SpectrumPullDescent
import ZilberPink.TangentMotionCriterion

/-!
# Infinitesimal solvability under pullback of the realized variation

The normalized frames on the two lines can be chosen independently.
The coefficients of the map need not be algebraic.
-/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Coordinates PlaneVariation LogDegree ScottMotion
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {P Q : Finset ℂ} {f : AffineLine.Space P → AffineLine.Space Q}
    (hf : (AffineLine.model P).RegularInCharts (AffineLine.model Q) f)
    {r : ℕ} {V : Variation (AffineLine.model Q) r} {d e : Fin r → ℤ} {v : Space d Q.card} {w : Space e P.card}
    (R : Realization V (fun t => system d Q.card (v,t))) (hs : scalarPart v = polePolynomial Q)
    (hn : NormalSplit Q (fun t => system d Q.card (v,t)) d)
    (S : Realization (V.pullback hf) (fun t => system e P.card (w,t))) (ht : scalarPart w = polePolynomial P)
    (hm : NormalSplit P (fun t => system e P.card (w,t)) e)

include hf R hs hn S ht hm in
theorem solvableTangents_pullback (h : SolvableTangents Q v) : SolvableTangents P w := by
  have hh := (integralSpectra_iff_solvable R hs hn).mpr h
  have hv := (omitsDisks_iff_spectra (x:=defaultMark Q) R hn.fitted.logarithmicEnds (analytic_image hn)).mpr hh
  have hw := omitsDisks_pullback hf (defaultMark P) hv
  exact (integralSpectra_iff_solvable S ht hm).mp
    ((omitsDisks_iff_spectra S hm.fitted.logarithmicEnds (analytic_image hm)).mp hw)

include hf R hs hn S ht hm in
theorem solvableTangents_pullback_iff (hc : ∃ x y, f x ≠ f y) :
    SolvableTangents P w ↔ SolvableTangents Q v := by
  rw [←integralSpectra_iff_solvable R hs hn,←integralSpectra_iff_solvable S ht hm]
  exact integralSpectra_pullback_iff hf hc R S hn.fitted.logarithmicEnds hm.fitted.logarithmicEnds
    (analytic_image hn) (analytic_image hm)

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
