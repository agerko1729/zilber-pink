import ZilberPink.DominantGraphMaps
import ZilberPink.PeriodOrderMoving

/-!
# An orbit estimate on the diagonal implies countability of dominant maps
-/

/-!
## Strict enlargements of a graph give strict enlargements of the diagonal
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

/-! ## Countability from the diagonal bound -/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace DominantMap

variable {A B : ModelObj} (F : DominantMap A B)

/-- A numerical rigidity condition on the target, with no
arithmetic restriction on the witnessing system. -/
def DiagonalBound (B : ModelObj) : Prop :=
  ∃ (r : ℕ) (V : Variation (B.product B).M r), ∀ S, diagonal B < S → V.data.a (diagonal B) < V.data.p S

theorem graph_movingSpecial (h : DiagonalBound B) : F.graph ∈ (A.product B).movingSpecials := by
  obtain ⟨r,V,hV⟩ := h
  let T := A.product B
  let W := V.pullback F.regular_square
  let z := Classical.arbitrary T.X
  obtain ⟨D⟩ := W.exists_monodromySplit_smooth T.smooth z
  let Q := D.moving.variation
  refine ⟨_,Q,z,rfl,D.fullLie,fun S hlt he => ?_⟩
  have ha : Q.data.a F.graph ≤ W.data.a F.graph :=
    (W.endSubsystem_representation T.smooth z D.moving).orbit_le _
  have hd : W.data.a F.graph = V.data.a (diagonal B) := by
    rw [(V.pullback_ranks F.regular_square (B.product B).smooth _).2,F.image_graph]
  have hp : Q.data.p S = V.data.p (F.regular_square.imageClosure S) :=
    (congrFun D.moving_period S).trans (V.pullback_period _ (B.product B).smooth S)
  have hh := hV _ (F.lt_image hlt)
  have hj := Q.domain_eq_smooth T.smooth hlt.le he.symm
  exact (ha.trans_lt (hd.le.trans_lt (hh.trans_le (hp.ge.trans (Q.period_le_domain _))))).ne hj

theorem countable_of_diagonal (h : DiagonalBound B) : Countable (DominantMap A B) := by
  letI := (A.product B).countable_movingSpecials.to_subtype
  let g : DominantMap A B → ↥(A.product B).movingSpecials := fun G => ⟨G.graph,G.graph_movingSpecial h⟩
  exact (show Injective g from fun _ _ he => graph_injective (congrArg Subtype.val he)).countable

end DominantMap
end
end ZilberPink.Coordinates
