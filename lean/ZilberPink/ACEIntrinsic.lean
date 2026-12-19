import ZilberPink.ACEHeight
import ZilberPink.ACERows
import ZilberPink.AATHeight

/-!
# Bounding intrinsic height by evaluation in one fixed degree

One marking per subvariety suffices. A fixed reference
polarization is used for the integral isometries.
-/

namespace ZilberPink.Coordinates.Variation

open Tensor DyadicOrbit.MatrixRows
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (z : X)

def testFormat : ℕ × ℕ := basisFormats r (MatrixWords.characterDegree V.weight V.label)
def rowDegree : ℕ := V.testFormat.1 * V.testFormat.2
def testDimension : ℕ := Fintype.card (Word r V.testFormat.1 V.testFormat.2)

structure GenericMark (Z : Subvariety X) where
  x : X
  mem : x ∈ (Z : Set X)
  generic : V.dimPointLie x = V.data.g Z
  e : RationalChange r
  integral : e.integral
  isometry : ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q x) v u

namespace GenericMark

variable {V z} {Z : Subvariety X} (s : V.GenericMark z Z)

def frame : Mat r := s.e.l * V.H s.x s.x
def group : Set (Mat r) := pointGroup V.weight V.label s.frame

theorem polarized : Polarized V.weight V.label (V.Q z) s.frame :=
  (V.polarized s.x s.x (V.covers s.x)).of_rational_isometry (V.polarized z z (V.covers z)) s.e s.isometry

theorem rational : RationalGroup s.group := rational_pointGroup V.weight V.label _ s.polarized.basis

theorem pointBasisHeight_le {H : ℕ} (h : BoundedRows s.group V.rowDegree H) :
    pointBasisHeight V.weight V.label s.frame ≤ actionBound V.testDimension H :=
  basisHeight_of_short_action s.polarized (fun _ hj => shortAction_of_boundedRows h (Nat.mul_le_mul_left _ hj))

end GenericMark

theorem height_of_boundedRows (hs : M.Smooth) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ Z : Subvariety X, ∀ (s : V.GenericMark z Z) (H : ℕ),
      BoundedRows s.group V.rowDegree H → V.intrinsicHeight Z ≤ C * actionBound V.testDimension H := by
  obtain ⟨C,hC,h⟩ := lengthBound_of_pointBasisHeight V.weight V.label (V.Q z)
  refine ⟨C,hC,fun Z s H hb => ?_⟩
  have hi := (V.intrinsicBound_transport_iff hs s.mem s.generic s.e s.integral s.isometry _).mpr (h s.frame)
  exact (V.intrinsicHeight_le Z hi).trans (Nat.mul_le_mul_left C (s.pointBasisHeight_le hb))

end
end ZilberPink.Coordinates.Variation
