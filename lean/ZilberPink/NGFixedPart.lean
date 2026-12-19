import ZilberPink.NGAlong
import ZilberPink.NGMaximum

/-!
# The fixed part from a bounded energy test

Simultaneous stationarity at a global maximum propagates
along paths. The two cuts of each Hodge layer determine
its component. Real and imaginary parts then give the
result for any complex vector with finite monodromy orbit.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter SplitAnalytic FixedPart

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {D : Pencil V.weight V.label} {x z : X} {v : Vec r}
    (hs : M.Smooth) (hD : D.Good)

include hs hD

private theorem transported_projections_real (hr : star v = v) (hv : V.FiniteMonodromyOrbit z v)
    (γ : Path (M.point x) (M.point z)) :
    ∀ p ∈ D.edges, V.transportedProjection γ v p = (projector V.label (V.H z z) p).mulVec v := by
  by_cases hn : v = 0
  · simp only [hn, transportedProjection, Matrix.mulVec_zero, implies_true]
  obtain ⟨a, δ, hm⟩ := V.exists_max_potential hs hD hr hn hv
  let u := V.transportedProjection δ v
  have h (y : X) (η : Path (M.point y) (M.point z)) (he : ∀ p ∈ D.edges, V.transportedProjection η v p = u p) :
      M.Near y fun t => ∀ p ∈ D.edges, (projector V.label ((V.transportChange η).l * V.H y t) p).mulVec v = u p := by
    let b := (V.transportChange η).v.mulVec v
    have he' : V.transportPotential D η v = V.transportPotential D δ v := D.potential_congr he
    have hh : M.Near y fun t => D.potential (V.Q y) (V.H y t) b ≤ D.potential (V.Q y) (V.H y y) b := by
      apply (V.open_connectedPatch hs y y (V.mem_connectedPatch y)).mono
      intro t ht
      obtain ⟨ξ, hξ⟩ := V.realizes_potential D ht η v
      exact (hξ.symm.le.trans (hm t ξ)).trans_eq (he'.symm.trans (V.transportPotential_eq D η v))
    apply (V.near_stationary_pencil hs hD ((V.transportChange η).real_mulVec_v hr)
      ((V.transportChange η).mulVec_v_ne_zero hn) hh).mono
    intro t ht p hp
    rw [← he p hp, V.transportedProjection_eq, project_transport]
    exact congrArg (V.transportChange η).l.mulVec (ht p hp)
  have hz := (V.transported_projections_iff hs D.edges h δ).mp (fun _ _ => rfl)
  have hx := (V.transported_projections_iff hs D.edges h γ).mpr hz
  exact fun p hp => (hx p hp).trans (hz p hp).symm

theorem transportedComponent_of_pencil (hv : V.FiniteMonodromyOrbit z v)
    (γ : Path (M.point x) (M.point z)) (p : ℤ) :
    hodgeComponent V.label (V.transportedFrame γ).val v p = hodgeComponent V.label (V.H z z) v p := by
  apply D.component_eq_of_projections _ p
  intro q hq
  exact V.finiteOrbit_real_test hv fun _ hr hu => V.transported_projections_real hs hD hr hu γ q hq

theorem transport_hodgeComponent_of_pencil (hv : V.FiniteMonodromyOrbit z v)
    (γ : Path (M.point z) (M.point x)) (p : ℤ) :
    (V.transportChange γ).l.mulVec (hodgeComponent V.label (V.H z z) v p) =
      hodgeComponent V.label (V.H x x) ((V.transportChange γ).l.mulVec v) p := by
  rw [← V.transportedComponent_of_pencil hs hD hv γ.symm p]
  change (V.transportChange γ).l.mulVec (hodgeComponent V.label ((V.transportChange γ.symm).l * V.H x x) v p) = _
  rw [component_transport, V.transportChange_symm, RationalChange.inv_l,
    Matrix.mulVec_mulVec, (V.transportChange γ).lv, Matrix.one_mulVec]
  rfl

end ZilberPink.Coordinates.Variation
