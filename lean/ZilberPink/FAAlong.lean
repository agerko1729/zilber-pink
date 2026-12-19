import ZilberPink.FAFrame
import ZilberPink.FATransport
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Propagation of a maximizing projection along paths
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter SplitAnalytic FiniteMonodromy FixedPart unitInterval
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x z : X} {p : ℤ} {v u : Vec r}

private theorem returning_projection_near (γ : Path (M.point z) (M.point x)) (t : I) (v : Vec r) (p : ℤ) :
    ∀ᶠ s in 𝓝 t, (projector V.label (V.returningFrame γ s) p).mulVec v =
      (projector V.label ((V.transportChange (initialPath γ t).symm).l * V.H (M.value (γ t)) (M.value (γ s))) p).mulVec v := by
  filter_upwards [V.transportAlong_near γ t] with s hs
  obtain ⟨h, he⟩ := hs
  let η : Path (M.point (M.value (γ t))) (M.point z) := (initialPath γ t).symm
  let δ : Path (M.point (M.value (γ s))) (M.point z) := (initialPath γ s).symm
  have hc : V.transportChange δ = V.transportChange η * V.transition h (V.covers _) := by
    change V.transition h (V.covers _) * V.transportAlong γ s = V.transportAlong γ t at he
    have hh (b : I) : V.transportChange (initialPath γ b).symm = (V.transportAlong γ b)⁻¹ :=
      (V.transportChange_symm _).trans (congrArg Inv.inv (V.transportChange_initialPath γ b))
    rw [show V.transportChange δ = _ from hh s, show V.transportChange η = _ from hh t, ← he,
      mul_inv_rev, inv_mul_cancel_right]
  rw [V.returningFrame_eq]
  exact proj_eq (V.polarized_transportedFrame δ).basis (V.polarized_in_marking η h).basis
    (V.transported_piece_of_transition h η δ hc) p v

variable [IrreducibleSpace X] (hs : M.Smooth)
    (hm : ∀ (y : X) (η : Path (M.point y) (M.point z)),
      energy V.weight p (V.Q z) (V.transportedProjection η v p) ≤ energy V.weight p (V.Q z) u)

include hs hm

private theorem maximizing_projection_near (γ : Path (M.point x) (M.point z))
    (hu : V.transportedProjection γ v p = u) :
    M.Near x fun y => (projector V.label ((V.transportChange γ).l * V.H x y) p).mulVec v = u := by
  let b := (V.transportChange γ).v.mulVec v
  have hb : M.Near x fun y => energy V.weight p (V.Q x) ((projector V.label (V.H x y) p).mulVec b) ≤
      energy V.weight p (V.Q x) ((projector V.label (V.H x x) p).mulVec b) := by
    apply (V.open_connectedPatch hs x x (V.mem_connectedPatch x)).mono
    intro y hy
    obtain ⟨η, hη⟩ := V.realizes_transported_pieces hy γ
    have he : V.transportedProjection η v p = (projector V.label ((V.transportChange γ).l * V.H x y) p).mulVec v :=
      proj_eq (V.polarized_transportedFrame η).basis
        (V.polarized_in_marking γ (V.connectedPatch_subset x hy)).basis hη p v
    have h := hm y η
    rwa [he, ← hu, V.transported_energy_eq, V.marked_projection_energy] at h
  apply (V.near_stationary_projection hs b hb).mono
  intro y hy
  rw [← hu, V.transportedProjection_eq, project_transport]
  exact congrArg (V.transportChange γ).l.mulVec hy

theorem maximizing_projection_iff (γ : Path (M.point x) (M.point z)) :
    V.transportedProjection γ v p = u ↔ (projector V.label (V.H z z) p).mulVec v = u := by
  let δ := γ.symm
  let P := fun t => (projector V.label (V.returningFrame δ t) p).mulVec v = u
  have hl : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    by_cases ht : P t
    · let y := M.value (δ t)
      let η : Path (M.point y) (M.point z) := (initialPath δ t).symm
      have hv : V.transportedProjection η v p = u := by
        change (projector V.label (V.returningFrame δ t) p).mulVec v = u at ht
        rwa [V.returningFrame_eq] at ht
      have h := V.maximizing_projection_near hs hm η hv
      have hn : ∀ᶠ a in 𝓝 (δ t), (projector V.label ((V.transportChange η).l * V.H y (M.value a)) p).mulVec v = u :=
        (M.eventually_point_iff y _).mpr h
      filter_upwards [V.returning_projection_near δ t v p, (δ.continuous.tendsto t).eventually hn] with s he h
      exact propext ⟨fun _ => ht, fun _ => he.trans h⟩
    · obtain ⟨F, hF, hC⟩ := V.returningFrame_local hs δ t
      have hc := continuousAt_projector hF hC (Eventually.of_forall (V.polarized_returningFrame δ)) p
      have hc' := continuousAt_mulVec (v := fun _ => v) hc continuousAt_const
      exact (hc'.eventually_ne ht).mono fun _ h => propext ⟨fun he => (h he).elim, fun he => (ht he).elim⟩
  have he := hl.apply_eq_of_preconnectedSpace 1 0
  simpa only [P, δ, returningFrame_one, returningFrame_zero, Path.symm_symm, transportedProjection] using iff_of_eq he

end ZilberPink.Coordinates.Variation
