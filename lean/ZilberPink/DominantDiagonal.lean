import ZilberPink.DominantGraphMaps

/-!
# Strict enlargements of a graph give strict enlargements of the diagonal
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace DominantMap

variable {A B : ModelObj} (F : DominantMap A B)

def square (u : (A.product B).X) : (B.product B).X := ⟨F.f u.fst,u.snd⟩

theorem regular_square : (A.product B).M.RegularInCharts (B.product B).M F.square :=
  (F.regular.comp (A.M.regular_fst B.M)).segreMk (A.M.regular_snd B.M)

abbrev diagonal (B : ModelObj) := (identity B).graph

theorem image_graph : F.regular_square.imageClosure F.graph = diagonal B := by
  apply SetLike.coe_injective
  change closure (F.square '' (F.graph : Set (A.product B).X)) = ((identity B).graph : Set (B.product B).X)
  rw [F.graph_set,← range_comp,show F.square ∘ F.pair = (identity B).pair ∘ F.f from rfl,range_comp]
  refine le_antisymm (closure_minimal ?_ (identity B).graph.isClosed) ?_
  · rintro _ ⟨x,_,rfl⟩
    exact ((identity B).mem_graph _).mpr rfl
  rw [(identity B).graph_set,← image_univ,← F.dense.closure_range]
  exact image_closure_subset_closure_image (identity B).regular_pair.continuous

theorem lt_image {Y : Subvariety (A.product B).X} (h : F.graph < Y) :
    diagonal B < F.regular_square.imageClosure Y := by
  have hle : diagonal B ≤ F.regular_square.imageClosure Y := by
    rw [← F.image_graph]
    exact closure_mono (image_mono h.le)
  refine lt_of_le_of_ne hle fun he => h.not_ge ?_
  intro x hx
  apply (F.mem_graph x).mpr
  have ht : F.square x ∈ (diagonal B : Set (B.product B).X) := he.ge (subset_closure ⟨x,hx,rfl⟩)
  exact ((identity B).mem_graph _).mp ht

end DominantMap
end
end ZilberPink.Coordinates
