import ZilberPink.DominantDiagonal
import ZilberPink.PeriodOrderMoving

/-!
# An orbit estimate on the diagonal implies countability of dominant maps
-/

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
