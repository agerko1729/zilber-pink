import ZilberPink.HeckeExcessRigidity
import ZilberPink.UFLocalComponents

/-!
# The synchronized rational outputs avoid every full orbit rank input
-/

namespace ZilberPink.Legendre.HeckeExcess

open Set Filter Coordinates DisjointCusp TriangleCusp
noncomputable section
variable {k : ℕ} [NeZero k] {S : Set (Family k)}

theorem rank_component (hp : Admissible S) {Z : Subvariety (Seed.base k).X}
    (hz : Z ∈ maximalMembers (inside (closure (Seed.put '' S)))) :
    (joint k).V.data.a ((Seed.out_regular k).imageClosure Z) < k := by
  letI := (Seed.base k).M.noetherian
  obtain ⟨D,hD,hd,hcov⟩ := exists_component_isolation isClosed_closure hz
  obtain ⟨E,hE,he,hreg⟩ := (Seed.base k).M.generic_immersedPlot Z
  obtain ⟨hc,hn⟩ := bounds_join (Y:=Z) ⟨hD,hd⟩ ⟨hE,he⟩
  have h : ¬ Seed.put '' S ⊆ D ∪ E := fun hs => hn (hz.1.trans (closure_minimal hs hc))
  obtain ⟨_,⟨G,hG,rfl⟩,ht⟩ := not_subset.mp h
  have hx := (hcov (subset_closure ⟨G,hG,rfl⟩)).resolve_right (fun h => ht (.inl h))
  obtain ⟨L⟩ := hreg _ hx (fun h => ht (.inr h))
  exact local_rank hp hz.1 hG hx L.toLocalPlot

theorem outputs_bound (hp : Admissible S) {Y : Subvariety (power k).X} (hy : (joint k).V.data.a Y = k) :
    ∃ D : Set (power k).X, IsClosed D ∧ ¬ (Y : Set (power k).X) ⊆ D ∧
      ∀ G ∈ S, Seed.out (Seed.put G) ∈ D := by
  letI := (Seed.base k).M.noetherian
  let H := maximalMembers (inside (closure (Seed.put '' S)))
  letI : Finite H := (finite_maximalMembers_inside isClosed_closure).to_subtype
  let f (C : H) := (Seed.out_regular k).imageClosure C.val
  have he (C : H) : IsClosed (f C : Set (power k).X) ∧ ¬ (Y : Set (power k).X) ⊆ f C := by
    refine ⟨(f C).isClosed,fun h => ?_⟩
    have hl := (joint k).V.domain_mono (show Y ≤ f C from h)
    rw [hy] at hl
    exact (rank_component hp C.property).not_ge hl
  obtain ⟨hc,hn⟩ := bounds_union he
  refine ⟨_,hc,hn,fun G hG => ?_⟩
  obtain ⟨Z,hZ,he⟩ := exists_maximal_inside isClosed_closure
    (show point (Seed.put G) ∈ inside (closure (Seed.put '' S)) from
      singleton_subset_iff.mpr (subset_closure ⟨G,hG,rfl⟩))
  exact mem_iUnion.mpr ⟨⟨Z,hZ⟩,subset_closure ⟨Seed.put G,he rfl,rfl⟩⟩

end
end ZilberPink.Legendre.HeckeExcess
