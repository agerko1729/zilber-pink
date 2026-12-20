import ZilberPink.MeridianOrbitRigidity
import ZilberPink.MeridianOrbitPlane
import ZilberPink.ScalarOrbitFamily

/-! Geometric finiteness at every parameter under the ordinary Lie centralizer test. -/

namespace ZilberPink.MeridianOrbit

open Set Filter Function Arithmetic Trace Energy Energy.Characters
open scoped Topology
noncomputable section

variable {r : ℕ} {X Y Z : Plane}

open Coordinates AffineLine ClosedFamily RiemannCover.Inertia GroupRigidity
variable {B : Type} [TopologicalSpace B] {q n : ℕ} (D : Family B q) (x : B)

variable (V : Variation (model (D.X x).P) r) (b : MeridianCircuit (planePoint (center D x)) n)
    (hr : ∑ j, lieCodim V (center D x) (V.loopMatrices (classicalLine (D.X x).P) (D.X x).w (b.loop j)) ≤ 2 * V.monodromyDimension (center D x))

include hr in
theorem finite_hodge_orbit : D.FiniteHodgeOrbit x V := by
  obtain ⟨E⟩ := V.exists_monodromySplit_smooth (smooth (D.X x).P) (center D x)
  have hd : ∑ j, lieCodim V (center D x) (V.piMatrices ((model (D.X x).P).point (center D x)) (circuitLoop b j)) ≤
      2 * V.monodromyDimension (center D x) := by
    simpa only [←planeLoops_matrix,circuit_eq D x b] using hr
  have hl (j : Fin n) : ∃ k : ℕ, 0 < k ∧ (E.moving.variation.dyadicPi (center D x) (eta _ (circuitLoop b j)) ^ k - 1)^E.s = 0 :=
    dyadic_meridian_power _ (circuitLoop_meridian b j)
  let S := split D x
  have hf := (model (D.X x).P).fundamental_fg (smooth (D.X x).P) ((model (D.X x).P).point (center D x))
  have he := finite_of_rigidity E (modelCircuit b) hd hl (S.completed hf).conjugation
    ((S.completed hf).continuous_action (completedMap_continuous _))
    (reorders_completed S hf (reorders_model D x b))
  refine orbit_of_model D x V ((S.finite_orbit_iff hf (V.continuous_matrixTrace (center D x)) (f := fun u : ℤ => (u:ℚ_[2]))
    Int.cast_injective ?_).mp he)
  intro a
  change (dyadic (V.integerPiMatrices (center D x)) (eta _ a)).trace = _
  rw [dyadic_eta,←AddMonoidHom.map_trace]
  rfl

include hr in
/-- No arithmeticity or genericity of the marking or of the punctures is assumed. -/
theorem vertical_lift (E : V.MonodromySplit (smooth (D.X x).P) (center D x)) : Nonempty (D.VerticalLift x V E) :=
  (D.finite_iff_verticalLift x V E).mp (finite_hodge_orbit D x V b hr)

include hr in
theorem scalar_lifts {S : Set (D.X x).G} (hg : Submonoid.closure S = ⊤) (hs : S.Finite) :
    ScalarOrbit.Lifting (ScalarOrbit.ordinary (D.action x) (D.hodgeTrace x V)) S r ∧
      (traceOrbit (D.action x) (D.hodgeTrace x V)).ncard ≤ ScalarOrbit.bound S r := by
  have h := finite_hodge_orbit D x V b hr
  have h' := ScalarOrbit.family_criteria D x V hg hs
  exact ⟨h'.lifting.mp h,h'.size h⟩

end
end ZilberPink.MeridianOrbit
