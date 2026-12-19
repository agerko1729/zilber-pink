import ZilberPink.AAIOrbit
import ZilberPink.SpreadCompletion
import ZilberPink.CharacterTotalOrbit

/-!
# Two maps on total fundamental groups above a pointed line restriction
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel.LineRestriction

open Energy.Characters Arithmetic DirectImage

variable {A : ModelObj} (R : A.M.LineRestriction) (x : R.curve.C.X)
    (D : FaithfulSpread A (R.curve.f x)) (E : FaithfulSpread R.curve.C x)
    {q : ℕ} (F : Family E.T.M.Points q)

/-- Only the two squares on the distinguished fibers and finite index
on the original total space are required. -/
structure Transport where
  e : (AffineLine.model R.curve.P).Loops (R.curve.proj.f x) ≃* (F.X (E.T.M.point E.b)).G
  base : E.total →* D.total
  plane : E.total →* FundamentalGroup F.Tube (F.mark (E.T.M.point E.b))
  finite : base.range.FiniteIndex
  base_fiber : ∀ a, base (E.toPointedSpread.fiberLoops a) =
    D.toPointedSpread.fiberLoops (R.curve.regular.loops x a)
  plane_fiber : ∀ a, plane (E.toPointedSpread.fiberLoops a) =
    F.vertical (E.T.M.point E.b) (e (R.curve.proj.regular.loops x a))

end ProjectiveModel.LineRestriction

end
end ZilberPink.Coordinates
