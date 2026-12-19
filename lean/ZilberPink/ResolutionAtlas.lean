import Mathlib.Topology.Compactification.StoneCech
import ZilberPink.CurveBoundaryCover
import ZilberPink.ResolutionAffine
import ZilberPink.ResolutionParameters
import ZilberPink.ResolutionRescale

/-!
# Compact analytic parametrizations on any irreducible projective model

The model can be locally closed and singular. The finitely many
parametrizations have coordinate divisors over the omitted set.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Metric ComplexGerms
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)

variable [IrreducibleSpace X]

theorem exists_boundaryChart_mem (F : Ultrafilter X) :
    ∃ D : M.BoundaryChart, D.covered ∈ F := by
  obtain ⟨j,x,hj,hx⟩ := M.exists_chart_limit F
  obtain ⟨S,T,hs,ht,he⟩ := M.exists_affinePiece_difference j x
  have hm : ∀ᶠ v in (F.map (M.chart j) : Filter (Vec n)), v ∈ S \ T := by
    rw [← he]
    exact hj.mono fun y hy => ⟨y,mem_univ _,hy,rfl⟩
  obtain ⟨d,k,g,hg,_,hl,hd⟩ := Resolution.exists_divisor_lift (F := F.map (M.chart j)) hx hs ht hm
  rw [← he] at hd
  exact M.exists_chart_of_divisor_lift hj hg hl hd

theorem hasBoundaryAtlas : M.HasBoundaryAtlas := by
  let S := fun D : M.BoundaryChart => {F : Ultrafilter X | D.covered ∈ F}
  have ho (D) : IsOpen (S D) := ultrafilter_isOpen_basic _
  have hc : univ ⊆ ⋃ D, S D := fun F _ => mem_iUnion.mpr (M.exists_boundaryChart_mem F)
  obtain ⟨A,hA⟩ := isCompact_univ.elim_finite_subcover S ho hc
  refine ⟨A,fun y => ?_⟩
  obtain ⟨D,hD,hy⟩ := mem_iUnion₂.mp (hA (mem_univ (pure y : Ultrafilter X)))
  exact ⟨D,hD,hy⟩

end
end ZilberPink.Coordinates.ProjectiveModel
