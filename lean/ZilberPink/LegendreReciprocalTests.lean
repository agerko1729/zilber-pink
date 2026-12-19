import ZilberPink.LegendreReciprocalPairPatch
import ZilberPink.LegendreReciprocalFinite
import ZilberPink.LegendreArithmeticFiniteness

/-!
# Arithmetic point tests for the two reciprocal systems

Finiteness and arithmetic descent of the numerical exceptions
give the point tests in the arithmetic patches of the system
and of its moving adjoint.
-/

namespace ZilberPink.Legendre.Reciprocal

open Set Coordinates AffineLine
noncomputable section

theorem finite_defined {r : ℕ} (V : Variation (model poles) r)
    (h : ∀ Y, Y ∈ V.data.numerical ↔ ∃ x ∈ simultaneous, (Y : Set Line) = {x}) :
    V.data.numerical.Finite ∧ ∀ Z ∈ V.data.numerical, Chow.DefinedOverAlgebraics base.M.chow (Z : Set Line) :=
  (finite_defined_iff stable h).mpr ⟨finite_simultaneous,fun _ hx => exceptional_algebraic hx.1⟩

theorem point_tests :
    system.HasPointJetBounds ∧ system.NumericalHeightBound ∧ base.NumericalBoundaryComparison system := by
  have hp (x : Line) : ∃ (m : ℕ) (L : (model poles).ImmersedPlot (whole Line) x m),
      Nonempty (system.ArithmeticPatch L) := by
    obtain ⟨L⟩ := (smooth poles).2.immersedPlot x
    exact ⟨_,L,⟨pairPatch L⟩⟩
  exact (ModelObj.point_jets_iff_finite_defined (B := base) stable (sdim_whole poles).le hp).mpr
    (finite_defined system numerical_iff)

variable {z : Line} (D : system.MonodromySplit (smooth poles) z)

theorem moving_numerical_iff (Y : Subvariety Line) :
    Y ∈ D.moving.variation.data.numerical ↔ ∃ x ∈ simultaneous, (Y : Set Line) = {x} :=
  Parameter.moving_numerical_iff (first_loop z) (second_loop z) D Y

theorem moving_tests :
    D.moving.variation.HasPointJetBounds ∧ D.moving.variation.NumericalHeightBound ∧
      base.NumericalBoundaryComparison D.moving.variation := by
  have hp (x : Line) : ∃ (m : ℕ) (L : (model poles).ImmersedPlot (whole Line) x m),
      Nonempty (D.moving.variation.ArithmeticPatch L) := by
    obtain ⟨L⟩ := (smooth poles).2.immersedPlot x
    exact ⟨_,L,⟨movingPatch L D⟩⟩
  exact (ModelObj.point_jets_iff_finite_defined (B := base) stable (sdim_whole poles).le hp).mpr
    (finite_defined D.moving.variation (moving_numerical_iff D))

end
end ZilberPink.Legendre.Reciprocal
