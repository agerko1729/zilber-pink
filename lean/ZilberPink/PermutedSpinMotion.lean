import ZilberPink.PermutedSpinExistence
import ZilberPink.SpinGlobalCriterion
import ZilberPink.EllipticMotionConclusion
import ZilberPink.PlaneVariationBracket

/-! Conjugate traces via a possibly permuted family of ternary ideals. -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine PlaneVariation Infinitesimal PathCover ScottMotion Infinitesimal.Equations.Filtered
variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r} {z : Space P} {ι : Type} [Fintype ι]
variable (D : V.MonodromySplit (smooth P) z) (K : Blocks D.moving.variation ι)
    (hK : ∀ j, ∃ J, IsAtom J ∧ Supported D J (K.part j))

include hK in
theorem omits_of_blocks (w : punctured P) : OmitsDisks V w := by
  obtain ⟨A,C,b,hA,hlog,hs,hb,he⟩ := D.exists_regular_bracket_realization
  exact (EllipticMotion.omits_iff_moving D).mpr
    (omitsDisks_of_localCorrections C hlog (localCorrections D K hK C hA hb he hs) w)

include hK in
theorem spectra_of_blocks {A : ℂ → Mat r} (C : Realization V A) (hA : LogarithmicEnds P A) :
    IntegralSpectra P A :=
  (omitsDisks_iff_spectra C hA (EllipticMotion.analytic_conjugates (C.regular_of_logarithmicEnds hA))).mp
    (omits_of_blocks D K hK (defaultMark P))

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
