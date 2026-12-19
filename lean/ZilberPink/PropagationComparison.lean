import ZilberPink.PropagationSpread
import ZilberPink.AtypicalLocusInduction

/-!
# Constructing the moving realization given a horizontal lift of the propagated system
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

namespace Transport
variable {R x D E F} (T : Transport R x D E F) {r : ℕ} (V : Variation A.M r)

variable {V} (J : V.MonodromySplit A.smooth (R.curve.f x))

/-- The horizontal extension step may shrink the subgroup or replace the
initial lift. An integral Betti inclusion by itself is insufficient. -/
theorem realization_of_propagation (h : T.Data J.moving.variation)
    (hf : D.HasIntegralInclusion J.moving.variation → ∃ L : D.MovingLift J, L.HasFlags) :
    Nonempty (V.MovingLoopRealization A.smooth) := by
  obtain ⟨L,hL⟩ := hf (T.betti_of_propagation J h).1
  letI := L.finite
  obtain ⟨P⟩ := exists_cosetFrames L.H
  obtain ⟨W,_⟩ := L.exists_realization P hL (fun _ _ => True) (fun _ _ _ => trivial)
  exact ⟨W⟩

end Transport

end ProjectiveModel.LineRestriction

end
end ZilberPink.Coordinates
