import ZilberPink.ChosenQuotient
import ZilberPink.PathContinuation

/-!
# The generic group in a reference marking

Take the union of point groups transported along all paths to
the reference point. On a smooth irreducible base the union
is the rational group obtained by transporting the group of
any maximal point along any such path.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) {x z : X}

/-- Point groups in the reference marking, allowing every path. -/
def genericGroup (z : X) : Set (Mat r) :=
  {T | ∃ (x : X) (γ : Path (M.point x) (M.point z)), T ∈ (V.transportChange γ).act '' V.markedGroup x x}

theorem transport_maps_genericGroup (γ : Path (M.point x) (M.point z)) :
    MapsTo (V.transportChange γ).act (V.genericGroup x) (V.genericGroup z) := by
  rintro _ ⟨y, η, T, ht, rfl⟩
  refine ⟨y, η.trans γ, T, ht, ?_⟩
  rw [V.transportChange_trans, RationalChange.comp_act]

theorem monodromy_maps_genericGroup (z : X) (e : RationalChange r) (he : e ∈ V.monodromyGroup z) :
    MapsTo e.act (V.genericGroup z) (V.genericGroup z) := by
  obtain ⟨γ, rfl⟩ := he
  exact V.transport_maps_genericGroup γ

variable [IrreducibleSpace X]

theorem genericGroup_subset_of_germ (hs : M.Smooth) {G : Set (Mat r)}
    (h : V.GroupGerm (whole X) z G z) : V.genericGroup z ⊆ G := by
  rintro _ ⟨x, γ, T, ht, rfl⟩
  have hp : ParametrizedAlong (whole X) γ :=
    fun t => ⟨_, hs.2.exists_local_plot (M.value (γ t))⟩
  let e := V.transportChange γ
  have hu : Function.Surjective e.act := Function.RightInverse.surjective e.act_reverse
  have he := V.groupGerm_along hp (e.act ⁻¹' G)
  rw [image_preimage_eq _ hu] at he
  exact ((he.mpr h).self (mem_univ x)).2 ht

theorem genericGroup_eq_transport (hs : M.Smooth) (hm : V.dimPointLie x = V.data.g (whole X))
    (γ : Path (M.point x) (M.point z)) :
    V.genericGroup z = (V.transportChange γ).act '' V.markedGroup x x := by
  refine Subset.antisymm ?_ (fun _ h => ⟨x, γ, h⟩)
  have hp : ParametrizedAlong (whole X) γ :=
    fun t => ⟨_, hs.2.exists_local_plot (M.value (γ t))⟩
  obtain ⟨A⟩ := hs.2.exists_local_plot x
  apply V.genericGroup_subset_of_germ hs
  exact (V.groupGerm_along hp _).mp (V.groupGerm_of_max A (V.covers x) hm)

theorem genericGroup_eq_of_max (hs : M.Smooth) (hm : V.dimPointLie z = V.data.g (whole X)) :
    V.genericGroup z = V.markedGroup z z :=
  (V.genericGroup_eq_transport hs hm (.refl _)).trans (V.monodromy_normalizes hs (.refl _) hm)

theorem rational_genericGroup (hs : M.Smooth) (z : X) : RationalGroup (V.genericGroup z) := by
  letI := M.pathConnected_points
  obtain ⟨x, _, hm⟩ := (V.group_isGreatest (whole X)).1
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  let e := V.transportChange γ
  have he : e.act '' V.markedGroup x x = pointGroup V.weight V.label (e.l * V.H x x) :=
    e.pointGroup_eq (fun p => (columnSpace_mul _ _ _).symm)
  rw [V.genericGroup_eq_transport hs hm γ, he]
  apply rational_pointGroup
  rw [Matrix.det_mul]
  exact mul_ne_zero e.det_left_ne_zero (V.polarized _ _ (V.covers x)).basis

end ZilberPink.Coordinates.Variation
