import ZilberPink.DominantArithmetic
import ZilberPink.SliceDominanceDense

/-!
# Arithmetic equivariance and the existence of an open set of attained values
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace DominantMap

variable {A B : ModelObj} (F : DominantMap A B)

theorem act (hA : A.M.StableOverAlgebraics) (hB : B.M.StableOverAlgebraics) (h : DiagonalBound B)
    (σ : ArithmeticAut) (x : A.X) : F.f (hA.act σ x) = hB.act σ (F.f x) := by
  have ht := F.defined_graph hA hB h
  have hu := ((A.M.stableOverAlgebraics_segre B.M hA hB).definedOverAlgebraics_iff_invariant F.graph.isClosed).mp ht σ
  have he := hu.subset (mem_image_of_mem _ (show F.pair x ∈ (F.graph : Set (A.product B).X) from
    (F.mem_graph _).mpr rfl))
  rw [A.M.act_segre B.M hA hB] at he
  exact (F.mem_graph _).mp he

theorem omitted_not_dense : closure ((range F.f)ᶜ) ≠ univ := by
  let S := (range F.f)ᶜ
  have he := F.regular.imageClosure_whole F.dense
  intro h
  have hk := F.regular.subset_closed_of_dense_image (whole A.X) (H:=S) (by rw [he]; exact subset_univ _)
    (by rw [h]; exact subset_univ _) isClosed_empty (fun x hx => (hx.2 (mem_range_self x)).elim)
  exact hk (mem_univ (Classical.arbitrary A.X))

end DominantMap
end
end ZilberPink.Coordinates
