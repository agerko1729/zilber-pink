import ZilberPink.SpinJetThree
import ZilberPink.PrimitiveMotionList

/-!
# Ordinary conjugate traces at small algebraic monodromy dimension
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine PathCover ScottMotion Infinitesimal.Equations.Filtered
variable {P : Finset ℂ} {r : ℕ}

theorem omits_of_dimension_le_five (V : Variation (model P) r) (w : punctured P)
    (h : V.monodromyDimension (ClosedFamily.mark w) ≤ 5) : OmitsDisks V w := by
  have ht : PrimitiveMotion.BoundedTest P w 5 := by
    intro s hs W hW
    have hw := (PrimitiveMotion.representatives_subset P w s hW).2.1
    exact of_rank_le_three W (by omega) w
  exact (PrimitiveMotion.boundedTest_iff 5).mp ht r V h

theorem integral_spectra_of_dimension_le_five {V : Variation (model P) r} {A : ℂ → Mat r}
    (C : Realization V A) (hA : LogarithmicEnds P A) (w : punctured P)
    (h : V.monodromyDimension (ClosedFamily.mark w) ≤ 5) : IntegralSpectra P A :=
  (omitsDisks_iff_spectra C hA (EllipticMotion.analytic_conjugates (C.regular_of_logarithmicEnds hA))).mp
    (omits_of_dimension_le_five V w h)

end
end ZilberPink.Fuchsian.SpinSquare
