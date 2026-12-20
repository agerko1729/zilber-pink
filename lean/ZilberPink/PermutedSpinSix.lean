import ZilberPink.PermutedSpinMotion
import ZilberPink.PermutedBlocksSystem
import ZilberPink.MotionSpectrumFixed

/-!
# Ordinary conjugate traces in moving rank six with a rational simple ideal

The ideal may be exchanged with its complement by monodromy. The
rank and weight of the original variation are unrestricted.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine PlaneVariation Infinitesimal PathCover ScottMotion Infinitesimal.Equations.Filtered
variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r} {z : Space P}
variable (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))
    (hs : D.s = 6) (hJ : IsAtom J) (hr : Defined (D.idealCoordinates J))

include hs hJ hr

theorem omits_six (w : punctured P) : OmitsDisks V w := by
  obtain ⟨K,hK⟩ := exists_blocks D J hs hJ hr
  exact omits_of_blocks D K hK w

theorem integral_spectra_six {A : ℂ → Mat r} (C : Realization V A) (hA : LogarithmicEnds P A) :
    IntegralSpectra P A := by
  obtain ⟨K,hK⟩ := exists_blocks D J hs hJ hr
  exact spectra_of_blocks D K hK C hA

theorem arithmetic_six (hp : ∀ t ∈ P, IsAlgebraic ℚ t) : ArithmeticConnection V :=
  (arithmetic_iff_omissions hp (defaultMark_algebraic P)).mpr (omits_six D J hs hJ hr (defaultMark P))

theorem realization_six : Nonempty (V.MovingLoopRealization (smooth P)) :=
  EllipticMotion.realization_of_omission (omits_six D J hs hJ hr (defaultMark P))

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
