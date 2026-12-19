import ZilberPink.PeriodRelationClopen

/-!
# A closed algebraic source missing a classical neighborhood has nondense image there
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open TopologicalSpace Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

theorem RegularInCharts.exists_closed_avoiding {f : X → T} (hf : M.RegularInCharts N f)
    {A : Set X} (hA : IsClosed A) {x : T} (h : N.Near x (fun y => y ∉ f '' A)) :
    ∃ D : Set T, IsClosed D ∧ x ∉ D ∧ f '' A ⊆ D := by
  letI := M.noetherian
  obtain ⟨S,hS,hcl,hir,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hA
  refine ⟨⋃ B ∈ S, closure (f '' B),hS.isClosed_biUnion (fun _ _ => isClosed_closure),?_,?_⟩
  · intro hx
    obtain ⟨B,hB,hx⟩ := mem_iUnion₂.mp hx
    let Z : Subvariety X := ⟨B,hir B hB,hcl B hB⟩
    have hh : N.point x ∈ N.value ⁻¹' (hf.imageClosure Z : Set T) := hx
    rw [hf.imageClosure_classical Z] at hh
    have hn := (N.eventually_point_iff x (fun u => N.value u ∉ f '' A)).mpr h
    obtain ⟨_,⟨_,⟨u,hu,rfl⟩,rfl⟩,hv⟩ := ((mem_closure_iff_frequently.mp hh).and_eventually hn).exists
    exact hv ⟨u,he.symm ▸ mem_sUnion.mpr ⟨B,hB,hu⟩,rfl⟩
  rintro _ ⟨y,hy,rfl⟩
  rw [he] at hy
  obtain ⟨B,hB,hy⟩ := mem_sUnion.mp hy
  exact mem_iUnion₂.mpr ⟨B,hB,subset_closure ⟨y,hy,rfl⟩⟩

end
end ZilberPink.Coordinates.ProjectiveModel
