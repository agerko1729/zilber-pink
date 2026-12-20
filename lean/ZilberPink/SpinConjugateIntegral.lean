import ZilberPink.SpinConjugateBranch
import ZilberPink.SpinLoopSpectrum

/-! Integral ordinary conjugate spectra from a single projective correspondence. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Infinitesimal Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open PathCover ScottMotion AffineLine Infinitesimal.Equations.Filtered
variable {P Q : Finset ℂ} {A : ℂ → Mat 3} {B : ℂ → Mat 2}
    {V : Variation (model P) 3} {W : Variation (model Q) 2}
    (h : Branch P Q A B) (R : Realization V A) (hA : LogarithmicEnds P A)
    (S : Realization W B) (hB : LogarithmicEnds Q B)
include h R hA S hB

theorem Branch.omitsDisks (y : punctured P) : OmitsDisks V y := by
  have hc : {z : ℂ | IsAlgebraic ℚ z}.Countable := by
    refine (countable_iUnion fun i => (HeightBox.scalars_finite i).countable).mono fun z hz => ?_
    exact mem_iUnion.mpr ((HeightBox.exists_scalars_iff _).mpr hz)
  refine EllipticMotion.omits_of_countable R hA hc ?_ y
  intro σ z
  obtain ⟨J⟩ := h.conjugate σ (R.regular_of_logarithmicEnds hA) (S.regular_of_logarithmicEnds hB)
  exact J.algebraic_spectrum R hA S hB z

theorem Branch.integral_spectra : IntegralSpectra P A :=
  (omitsDisks_iff_spectra R hA (EllipticMotion.analytic_conjugates (R.regular_of_logarithmicEnds hA))).mp
    (h.omitsDisks R hA S hB (defaultMark P))

end
end ZilberPink.Fuchsian.SpinSquare
