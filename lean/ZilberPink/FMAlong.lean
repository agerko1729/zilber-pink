import ZilberPink.FMChart
import ZilberPink.FMFiber
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Maximizers along transport paths

If the higher Hodge layers are fixed after transport, membership
of a maximizing vector in the next layer is locally constant
along each path.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter FiniteMonodromy unitInterval
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x z : X} {p : ℤ}

/-- Every transported splitting contains the entire union in this layer. -/
def FixedLayer (z : X) (p : ℤ) : Prop :=
  ∀ (x : X) (γ : Path (M.point x) (M.point z)),
    V.transportedLayer z p ⊆ piece V.label (V.transportedFrame γ).val p

private theorem returning_piece_near (γ : Path (M.point z) (M.point x)) (t : I) :
    ∀ᶠ u in 𝓝 t, ∀ p, piece V.label (V.returningFrame γ u) p =
      piece V.label ((V.transportChange (initialPath γ t).symm).l * V.H (M.value (γ t)) (M.value (γ u))) p := by
  filter_upwards [V.transportAlong_near γ t] with u hu p
  obtain ⟨h, he⟩ := hu
  rw [V.returningFrame_eq]
  refine V.transported_piece_of_transition h (initialPath γ t).symm (initialPath γ u).symm ?_ p
  change V.transition h (V.covers _) * V.transportAlong γ u = V.transportAlong γ t at he
  have hh (s : I) : V.transportChange (initialPath γ s).symm = (V.transportAlong γ s)⁻¹ :=
    (V.transportChange_symm _).trans (congrArg Inv.inv (V.transportChange_initialPath γ s))
  calc
    V.transportChange (initialPath γ u).symm = (V.transportAlong γ u)⁻¹ := hh u
    _ = (V.transportAlong γ t)⁻¹ * V.transition h (V.covers _) := by
      rw [← he, mul_inv_rev, inv_mul_cancel_right]
    _ = _ := congrArg (· * V.transition h (V.covers _)) (hh t).symm

variable [IrreducibleSpace X] (hs : M.Smooth) (hf : ∀ q, p < q → V.FixedLayer z q)
    {L : Vec r →L[ℂ] ℂ} {m : ℝ} (hm : 0 < m)
    (hb : ∀ v ∈ V.transportedLayer z p, ‖L v‖ ^ 2 ≤ m * energy V.weight p (V.Q z) v)
    {v : Vec r} (heq : ‖L v‖ ^ 2 = m * energy V.weight p (V.Q z) v)

include hs hf hm hb heq

private theorem persists_in_marking (γ : Path (M.point x) (M.point z))
    (hv : v ∈ piece V.label (V.transportedFrame γ).val p) :
    M.Near x (fun y => v ∈ piece V.label ((V.transportChange γ).l * V.H x y) p) := by
  have hp := V.open_connectedPatch hs x x (V.mem_connectedPatch x)
  refine V.near_maximizing_vector hs (V.transportChange γ).det_left_ne_zero ?_ hm ?_ hv heq
  · apply hp.mono
    intro y hy
    obtain ⟨η, hη⟩ := V.realizes_transported_pieces hy γ
    refine ⟨V.polarized_in_marking γ (V.connectedPatch_subset x hy), fun q hq u hu => ?_⟩
    exact hf q hq x γ ⟨y, η, (hη q).ge hu⟩
  apply hp.mono
  intro y hy u hu
  obtain ⟨η, hη⟩ := V.realizes_transported_pieces hy γ
  exact hb u ⟨y, η, (hη p).ge hu⟩

private theorem maximizing_returning_iff (γ : Path (M.point z) (M.point x)) :
    v ∈ piece V.label (V.transportedFrame γ.symm).val p ↔ v ∈ piece V.label (V.H z z) p := by
  let P := fun t => v ∈ piece V.label (V.returningFrame γ t) p
  have hl : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    by_cases ht : P t
    · let y := M.value (γ t)
      let η : Path (M.point y) (M.point z) := (initialPath γ t).symm
      have hv : v ∈ piece V.label (V.transportedFrame η).val p := by
        change v ∈ piece V.label (V.returningFrame γ t) p at ht
        rwa [V.returningFrame_eq] at ht
      have h' := V.persists_in_marking hs hf hm hb heq η hv
      have hn : ∀ᶠ a in 𝓝 (γ t), v ∈ piece V.label ((V.transportChange η).l * V.H y (M.value a)) p :=
        (M.eventually_point_iff y _).mpr h'
      filter_upwards [V.returning_piece_near γ t, (γ.continuous.tendsto t).eventually hn] with s he h
      exact propext ⟨fun _ => ht, fun _ => (he p).ge h⟩
    · obtain ⟨F, hF, hC⟩ := V.returningFrame_local hs γ t
      have he := eventually_piece (p := p) (v := fun _ => v) hF continuousAt_const hC
        (Eventually.of_forall (V.polarized_returningFrame γ))
      exact he.mono fun _ h => propext ⟨h, fun h' => (ht h').elim⟩
  have he := hl.apply_eq_of_preconnectedSpace 1 0
  simpa only [P, returningFrame_one, returningFrame_zero] using iff_of_eq he

theorem maximizing_vector_mem (hv : v ∈ V.transportedLayer z p) (γ : Path (M.point x) (M.point z)) :
    v ∈ piece V.label (V.transportedFrame γ).val p := by
  obtain ⟨y, η, hv⟩ := hv
  have h₁ := V.maximizing_returning_iff hs hf hm hb heq η.symm
  have h₂ := V.maximizing_returning_iff hs hf hm hb heq γ.symm
  rw [Path.symm_symm] at h₁ h₂
  exact h₂.mpr (h₁.mp hv)

end ZilberPink.Coordinates.Variation
