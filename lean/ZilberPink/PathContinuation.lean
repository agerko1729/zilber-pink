import ZilberPink.GermTransport
import ZilberPink.PartialTransport

/-!
# Continuing a generic group along any path with local parametrizations

Conjugate the proposed bound by parallel transport to the current
point. Whether this bounds all point groups on a relative germ is
locally constant along the path. This works wherever the whole
nearby subvariety is recovered by a single plot.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set unitInterval
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {Y Z : Subvariety X} {x y : X}

/-- A local parametrization of the indicated subset at every
point of the path. The dimension may depend on the point. -/
def ParametrizedAlong (Y : Subvariety X) (γ : Path (M.point x) (M.point y)) : Prop :=
  ∀ t, ∃ d, Nonempty (M.LocalPlot (Y : Set X) (M.value (γ t)) d)

variable {γ : Path (M.point x) (M.point y)}

theorem ParametrizedAlong.lands (h : ParametrizedAlong Y γ) (t : I) : M.value (γ t) ∈ (Y : Set X) := by
  obtain ⟨_, ⟨A⟩⟩ := h t
  exact A.center ▸ A.lands.self_of_nhds

private theorem preimage_comp_image (e f : RationalChange r) (G : Set (Mat r)) :
    e.act ⁻¹' ((e.comp f).act '' G) = f.act '' G := by
  have hi : Function.Injective e.act := Function.LeftInverse.injective e.reverse_act
  rw [show (e.comp f).act = e.act ∘ f.act from funext (e.comp_act f), image_comp,
    preimage_image_eq _ hi]

/-- Testing any bound on a germ is invariant under transport. -/
theorem groupGerm_along (h : ParametrizedAlong Y γ) (G : Set (Mat r)) :
    V.GroupGerm Y x G x ↔ V.GroupGerm Y y ((V.transportChange γ).act '' G) y := by
  let a := fun t : I => M.value (γ t)
  let F := fun t => (V.transportAlong γ t).act '' G
  let P := fun t => V.GroupGerm Y (a t) (F t) (a t)
  have hl : IsLocallyConstant P := by
    refine (IsLocallyConstant.iff_eventually_eq P).mpr fun t => ?_
    obtain ⟨_, ⟨A⟩⟩ := h t
    have hn := V.near_groupGerm_iff A (V.covers (a t)) (F t)
    have hh : ∀ᶠ z in 𝓝 (γ t), M.value z ∈ (Y : Set X) →
        (V.GroupGerm Y (a t) (F t) (M.value z) ↔ P t) :=
      (M.eventually_point_iff (a t) _).mpr hn
    filter_upwards [V.transportAlong_near γ t, (γ.continuous.tendsto t).eventually hh] with u hu hy
    obtain ⟨hp, he⟩ := hu
    have hF : (V.transition hp (V.covers (a u))).act ⁻¹' F t = F u := by
      unfold F
      rw [← he, preimage_comp_image]
    have hg := V.groupGerm_preimage_iff (Y := Y) (G := F t) hp (V.covers (a u))
    rw [hF] at hg
    exact propext (hg.trans (hy (h.lands u)))
  have he : F 0 = G := by
    unfold F
    rw [V.transportAlong_zero]
    rw [show (RationalChange.ofLattice (LinearEquiv.refl ℤ (Fin r → ℤ))).act = id
      from funext RationalChange.ofLattice_refl_act, image_id]
  have hf : F 1 = (V.transportChange γ).act '' G := by simp [F]
  have hP := hl.apply_eq_of_preconnectedSpace 0 1
  simp only [P, a, Path.source, Path.target, ProjectiveModel.value_point, he, hf] at hP
  exact iff_of_eq hP

variable [IrreducibleSpace X]

/-- The inclusion holds for every such path to a maximal point. -/
theorem group_inclusion_along (h : ParametrizedAlong Y γ) (hm : V.dimPointLie y = V.data.g Y) :
    (V.transportChange γ).act '' V.markedGroup x x ⊆ V.markedGroup y y := by
  have hx : x ∈ (Y : Set X) := by simpa using h.lands 0
  have hy : ∃ d, Nonempty (M.LocalPlot (Y : Set X) y d) := by simpa using h 1
  obtain ⟨_, ⟨A⟩⟩ := hy
  let e := V.transportChange γ
  have hs : Function.Surjective e.act := Function.RightInverse.surjective e.act_reverse
  have hh := V.groupGerm_along h (e.act ⁻¹' V.markedGroup y y)
  rw [image_preimage_eq _ hs] at hh
  exact image_subset_iff.mpr ((hh.mpr (V.groupGerm_of_max A (V.covers y) hm)).self hx).2

/-- In particular, monodromy normalizes the group at a
maximal point of a smooth base. -/
theorem monodromy_normalizes (hs : M.Smooth) (γ : Path (M.point x) (M.point x))
    (hx : V.dimPointLie x = V.data.g (whole X)) :
    (V.transportChange γ).act '' V.markedGroup x x = V.markedGroup x x := by
  have hp : ParametrizedAlong (whole X) γ := fun t => ⟨_, hs.2.exists_local_plot (M.value (γ t))⟩
  exact (V.image_eq_iff_label_eq (V.covers x) (V.covers x) hx hx _ (V.group_inclusion_along hp hx)).mpr rfl

end ZilberPink.Coordinates.Variation
