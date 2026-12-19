import ZilberPink.MultisectionDominant

/-!
# Finite index on the fundamental group under dominance

The loop image of the multisection has finite index
over the dense open. Inclusion of that open surjects on
the fundamental group of the smooth target.
-/

namespace ZilberPink.Coordinates

open Function

private theorem finiteIndex_image {G H : Type} [Group G] [Group H] (ρ : G →* H)
    (hρ : Surjective ρ) (L : Subgroup G) [L.FiniteIndex] : (L.map ρ).FiniteIndex := by
  constructor
  rw [← Subgroup.relIndex_top_right,← Subgroup.map_top_of_surjective ρ hρ,
    Subgroup.relIndex_map_map,top_sup_eq,Subgroup.relIndex_top_right]
  haveI : (L ⊔ ρ.ker).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_left
  exact Subgroup.FiniteIndex.index_ne_zero

variable {A B : ModelObj} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)

theorem ProjectiveModel.RegularInCharts.finiteIndex_of_denseRange (hd : DenseRange f) (y : A.M.Points) :
    (FundamentalGroup.map hf.onPoints y).range.FiniteIndex := by
  obtain ⟨R⟩ := hf.exists_multisection hd
  let j : R.O.M.Loops R.w →* B.M.Loops (f R.z) := R.incl.loops R.w
  let L := (R.map.loops R.y).range
  haveI : L.FiniteIndex := PathCover.finite_index_of_finite_fiber R.cover (R.C.M.point R.y) R.finite
  have hj : Surjective j := B.M.restrictOpen_loops B.smooth R.isOpen _
  have hLj : (L.map j).FiniteIndex := finiteIndex_image j hj L
  have hi : L.map j ≤ (hf.loops R.z).range := by
    rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
    exact ⟨_,R.loops u⟩
  have hx : (hf.loops R.z).range.FiniteIndex := @Subgroup.finiteIndex_of_le _ _ _ _ hLj hi
  letI := A.M.pathConnected_points
  let δ := PathConnectedSpace.somePath (A.M.point R.z) y
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath (δ.map hf.onPoints.continuous)
  let K := (hf.loops R.z).range.map e.toMonoidHom
  haveI : K.FiniteIndex := @finiteIndex_image _ _ _ _ e.toMonoidHom e.surjective _ hx
  apply Subgroup.finiteIndex_of_le (H := K)
  rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
  exact ⟨_,PathCover.map_change_point hf.onPoints δ u⟩

end ZilberPink.Coordinates
