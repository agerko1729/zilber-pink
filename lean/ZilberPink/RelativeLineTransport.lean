import ZilberPink.RelativeLineBase
import ZilberPink.RelativeLineFiber
import ZilberPink.PropagationIndex

/-!
# Transport over the spread of a pointed line restriction

Only the distinguished curve needs to cover the plane or
to surject on the fundamental group of the original model.
The spread obtained here is compatible with both projections
and sections at the level of fundamental groups.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.LineRestriction

open Function Energy.Characters
noncomputable section

variable {A : ModelObj} (R : A.M.LineRestriction) (x : R.curve.C.X)
  (D : FaithfulSpread A (R.curve.f x)) (H : RelativeLine.Diagram R x D.toPointedSpread)

def transport : Transport R x D H.spread H.family where
  e := H.e
  base := H.base
  plane := H.plane
  finite := Transport.finite_of_parameters R x D H.spread H.base H.base_fiber H.finiteIndex_projection
  base_fiber := H.base_fiber
  plane_fiber := H.plane_fiber

theorem exists_transport : ∃ (E : FaithfulSpread R.curve.C x) (F : Family E.T.M.Points R.curve.P.card),
    Nonempty (Transport R x D E F) := by
  obtain ⟨H⟩ := RelativeLine.exists_diagram R x D.toPointedSpread
  exact ⟨H.spread,H.family,⟨R.transport x D H⟩⟩

end
end ZilberPink.Coordinates.ProjectiveModel.LineRestriction
