import ZilberPink.PGAmbientGraph
import ZilberPink.AALGraph
import ZilberPink.CountableMovingSpecial

/-!
# Dominant regular maps and graphs over the diagonal
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

structure DominantMap (A B : ModelObj) where
  f : A.X → B.X
  regular : A.M.RegularInCharts B.M f
  dense : DenseRange f

namespace DominantMap

variable {A B : ModelObj} (F : DominantMap A B)

def identity (B : ModelObj) : DominantMap B B := ⟨id,B.M.regular_id,surjective_id.denseRange⟩

def pair (x : A.X) : (A.product B).X := ⟨x,F.f x⟩

theorem regular_pair : A.M.RegularInCharts (A.product B).M F.pair := A.M.regular_id.segreMk F.regular

def graph : Subvariety (A.product B).X := F.regular_pair.imageClosure (whole A.X)

theorem graph_set : (F.graph : Set (A.product B).X) = range F.pair := by
  change closure (F.pair '' univ) = _
  have h : IsClosed (range F.pair) := F.regular.isClosedEmbedding_graph.isClosed_range
  rw [image_univ,h.closure_eq]

theorem mem_graph (u : (A.product B).X) : u ∈ (F.graph : Set (A.product B).X) ↔ F.f u.fst = u.snd := by
  rw [F.graph_set]
  exact ⟨by rintro ⟨x,rfl⟩; rfl,fun h => ⟨u.fst,ProjectiveModel.Product.ext rfl h⟩⟩

theorem graph_dim : sdim F.graph = sdim (whole A.X) :=
  F.regular_pair.sdim_imageClosure_eq_of_injOn _ F.regular.isClosedEmbedding_graph.injective.injOn

theorem graph_injective : Injective (graph : DominantMap A B → Subvariety (A.product B).X) := by
  intro G H he
  have ht : G.f = H.f := funext fun x => (G.mem_graph (H.pair x)).mp (he.symm ▸ (H.mem_graph _).mpr rfl)
  cases G; cases H
  cases ht
  rfl

end DominantMap
end
end ZilberPink.Coordinates
