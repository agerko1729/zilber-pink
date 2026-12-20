import ZilberPink.MeridianOrbitBetti
import ZilberPink.MeridianOrbitEnvelope

/-! Betti inclusion for rigid systems with arbitrary complex punctures. -/

namespace ZilberPink.MeridianOrbit

open Set Filter Function Arithmetic Trace Energy Energy.Characters
open scoped Topology
noncomputable section

variable {r : ℕ} {X Y Z : Plane}

open Coordinates AffineLine ClosedFamily RiemannCover.Inertia GroupRigidity

private def Ready (X : Plane) : Prop :=
  ∀ (r n : ℕ) (V : Variation (model X.P) r) (b : MeridianCircuit X.w n),
    (∑ j, lieCodim V (mark X.w) (V.loopMatrices (classicalLine X.P) X.w (b.loop j)) ≤
      2 * V.monodromyDimension (mark X.w)) → V.StableBetti (A := plane X.P) (mark X.w)

private theorem ready (X : Plane) : Ready X := by
  obtain ⟨T,ht,v,D,t,h,he⟩ := exists_family X
  rw [←he]
  intro r n V b hr
  exact stable_of_finite h t V (finite_hodge_orbit D t V b hr)

variable {P : Finset ℂ} {x : Space P} (V : Variation (model P) r)
    {n : ℕ} (b : MeridianCircuit (planePoint x) n)
    (hr : ∑ j, lieCodim V x (V.loopMatrices (classicalLine P) (planePoint x) (b.loop j)) ≤
      2 * V.monodromyDimension x)

include hr in
/-- No algebraicity is required, including at the center of the meridian circuit. -/
theorem stable_betti (y : Space P) : V.StableBetti (A := plane P) y :=
  (ready ⟨P,planePoint x⟩ r n V b hr).change_point y

include hr in
theorem primitive_spread {y : Space P} (E : FaithfulSpread (plane P) y) :
    E.HasPrimitiveInclusion V :=
  (E.finite_iff_primitive V).mp ((E.finite_iff_stableBetti V y).mpr (stable_betti V b hr y))

end
end ZilberPink.MeridianOrbit
