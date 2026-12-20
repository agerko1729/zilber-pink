import ZilberPink.DominantConjugate
import ZilberPink.DominantGraphSpecial
import ZilberPink.ADCCountable

/-!
# Arithmetic descent of graphs with the diagonal orbit estimate
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace DominantMap

variable {A B : ModelObj} (F : DominantMap A B)

variable (hA : A.M.StableOverAlgebraics) (hB : B.M.StableOverAlgebraics)

theorem conjugate_graph (σ : ArithmeticAut) :
    (A.M.stableOverAlgebraics_segre B.M hA hB).act σ '' (F.graph : Set (A.product B).X) =
      ((F.conjugate hA hB σ).graph : Set (A.product B).X) := by
  let G := F.conjugate hA hB σ
  have he (x : A.X) : (A.M.stableOverAlgebraics_segre B.M hA hB).act σ (F.pair x) = G.pair (hA.act σ x) := by
    rw [A.M.act_segre B.M hA hB]
    exact ProjectiveModel.Product.ext rfl (F.changeField_apply hA hB σ x).symm
  rw [F.graph_set,G.graph_set]
  apply Subset.antisymm
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,(he x).symm⟩
  rintro _ ⟨y,rfl⟩
  obtain ⟨x,rfl⟩ := (hA.act σ).surjective y
  exact ⟨_,mem_range_self x,he x⟩

include hA hB in
theorem defined_graph (h : DiagonalBound B) :
    Chow.DefinedOverAlgebraics (A.product B).M.chow (F.graph : Set (A.product B).X) := by
  letI := countable_of_diagonal (A:=A) h
  apply (A.M.stableOverAlgebraics_segre B.M hA hB).definedOverAlgebraics_of_countable_orbit F.graph.isClosed
  apply (countable_range (fun G : DominantMap A B => (G.graph : Set (A.product B).X))).mono
  rintro _ ⟨σ,rfl⟩
  exact ⟨_,(F.conjugate_graph hA hB σ).symm⟩

end DominantMap
end
end ZilberPink.Coordinates
