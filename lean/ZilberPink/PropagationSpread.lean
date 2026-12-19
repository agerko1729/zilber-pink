import ZilberPink.SpreadBetti
import ZilberPink.PropagationFinite
import ZilberPink.AdherenceDatum
import ZilberPink.SpreadInduction

/-!
# From propagation in the parameters of a plane family to integral Betti realization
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

/-- Propagation is tested on the induced line system, at the distinguished
mark of the spread of the curve. -/
abbrev Data := ComplexGerms.PropagationData E.T F (T.label V)

theorem finite_of_propagation (h : T.Data V) : D.FiniteTraceOrbit V := by
  letI := E.T.smooth.2.locPathConnected_points
  exact T.finiteTraceOrbit V (h.finiteIndex E.generic)

variable {V} (J : V.MonodromySplit A.smooth (R.curve.f x))

theorem betti_of_propagation (h : T.Data J.moving.variation) :
    D.HasIntegralInclusion J.moving.variation ∧ Nonempty (D.MovingLift J) := by
  have he := T.finite_of_propagation J.moving.variation h
  exact ⟨(D.finite_iff_integral_inclusion J).mp he,(D.finite_iff_movingLift J).mp he⟩

/-- Horizontal flags and power estimates on the stable total space
are additional requirements. -/
theorem finiteOptima_of_propagation (h : T.Data J.moving.variation)
    (hf : ∀ L : D.MovingLift J, L.HasFlags)
    (hp : ∀ W : WeightedVariation D.S.M 0, D.S.ArithmeticJointFinite W) : V.FiniteOptima := by
  obtain ⟨L⟩ := (T.betti_of_propagation J h).2
  exact L.finiteOptima (hf L) (fun W _ => hp W)

end Transport

end ProjectiveModel.LineRestriction

end
end ZilberPink.Coordinates
