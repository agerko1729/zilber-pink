import ZilberPink.WallPlotClosed
import ZilberPink.CrossingPullback

/-! # Algebraicity after a regular surjection from a smooth divisor complement -/

namespace ZilberPink.Coordinates

open Set

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

def ProjectiveModel.HasSingleBoundaryCover (M : ProjectiveModel X n) : Prop :=
  ∃ (B : ModelObj) (U : Set B.X) (ho : IsOpen U) (_ : IrreducibleSpace U)
    (f : U → X) (_ : (B.M.restrictOpen ho).RegularInCharts M f),
      B.M.ClassicallyCompact ∧ Function.Surjective f ∧ B.M.SingleBoundary U

theorem ProjectiveModel.SingleBoundary.hasSingleBoundaryCover [IrreducibleSpace X]
    {U : Set X} [IrreducibleSpace U] (h : M.SingleBoundary U) (ho : IsOpen U)
    (hs : M.Smooth) (hk : M.ClassicallyCompact) :
    (M.restrictOpen ho).HasSingleBoundaryCover :=
  ⟨⟨X,n,M,hs⟩,U,ho,inferInstance,id,(M.restrictOpen ho).regular_id,hk,Function.surjective_id,h⟩

theorem ProjectiveModel.HasSingleBoundaryCover.crossing (h : M.HasSingleBoundaryCover) :
    M.HasCrossingCover := by
  obtain ⟨B,U,ho,hr,f,hf,hk,hd,hb⟩ := h
  exact ⟨B,U,ho,hr,f,hf,hk,hd,hb.coordinate⟩

namespace Variation

variable [IrreducibleSpace X] (V : Variation M r) (hs : M.Smooth) (hc : M.HasSingleBoundaryCover)

include hs hc

theorem isClosed_classCount_of_singleBoundary_cover (hw : V.weight = 0) (K l : ℕ) :
    IsClosed {x | l ≤ V.classCount K x} := by
  obtain ⟨B,U,ho,_,f,hf,hk,hd,hb⟩ := hc
  have ha := ProjectiveModel.PlotAnalyticSet.isClosed_points (V.analytic_classCount hw K l) hs.2
  exact (hf.isClosed_iff_preimage hd ha).mpr ((V.pullback hf).isClosed_classCount_of_singleBoundary B.smooth hk hb hw K l)

theorem boundedComponents_of_singleBoundary_cover (hw : V.weight = 0) : V.HasBoundedComponents :=
  V.boundedComponents_of_closed_counts hw hs.2 (V.isClosed_classCount_of_singleBoundary_cover hs hc hw)

theorem closedTensorOrbits_of_singleBoundary_cover : V.ClosedTensorOrbits :=
  V.closedTensorOrbits_of_boundedComponents fun m k => (V.tensorVariation m k).boundedComponents_of_singleBoundary_cover hs hc rfl

theorem closedTransported_of_singleBoundary_cover : V.ClosedTransported :=
  V.closedTransported_of_tensorOrbits (V.closedTensorOrbits_of_singleBoundary_cover hs hc)

end Variation
end ZilberPink.Coordinates
