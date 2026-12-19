import ZilberPink.CuspEquationsClosed
import ZilberPink.WallPlotCover

/-! # Algebraicity of bounded Hodge selections after a regular surjection -/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

def BoundedBoundaryCover : Prop :=
  ∃ (B : ModelObj) (U : Set B.X) (ho : IsOpen U) (_ : IrreducibleSpace U)
    (f : U → X) (hf : (B.M.restrictOpen ho).RegularInCharts M f),
      B.M.ClassicallyCompact ∧ Function.Surjective f ∧ (V.pullback hf).BoundedBoundary

def CommonBoundaryCover : Prop :=
  ∃ (B : ModelObj) (U : Set B.X) (ho : IsOpen U) (_ : IrreducibleSpace U)
    (f : U → X) (hf : (B.M.restrictOpen ho).RegularInCharts M f),
      B.M.ClassicallyCompact ∧ Function.Surjective f ∧ (V.pullback hf).CommonBoundary

theorem CommonBoundaryCover.bounded {V : Variation M r} (hc : V.CommonBoundaryCover) (hw : V.weight = 0) :
    V.BoundedBoundaryCover := by
  obtain ⟨B,U,ho,hU,f,hf,hk,hd,hb⟩ := hc
  exact ⟨B,U,ho,hU,f,hf,hk,hd,hb.bounded hw⟩

variable [IrreducibleSpace X] (hs : M.Smooth)
include hs

theorem isClosed_classCount_of_boundedBoundary_cover (hc : V.BoundedBoundaryCover) (hw : V.weight = 0) (K l : ℕ) :
    IsClosed {x | l ≤ V.classCount K x} := by
  obtain ⟨B,U,ho,_,f,hf,hk,hd,hb⟩ := hc
  have ha := ProjectiveModel.PlotAnalyticSet.isClosed_points (V.analytic_classCount hw K l) hs.2
  exact (hf.isClosed_iff_preimage hd ha).mpr ((V.pullback hf).isClosed_classCount_of_boundedBoundary B.smooth hk hb hw K l)

theorem boundedComponents_of_boundedBoundary_cover (hc : V.BoundedBoundaryCover) (hw : V.weight = 0) : V.HasBoundedComponents :=
  V.boundedComponents_of_closed_counts hw hs.2 (V.isClosed_classCount_of_boundedBoundary_cover hs hc hw)

theorem boundedComponents_of_commonBoundary_cover (hc : V.CommonBoundaryCover) (hw : V.weight = 0) : V.HasBoundedComponents :=
  V.boundedComponents_of_boundedBoundary_cover hs (hc.bounded hw) hw

theorem closedTensorOrbits_of_boundedBoundary_covers (hc : ∀ m k, (V.tensorVariation m k).BoundedBoundaryCover) : V.ClosedTensorOrbits :=
  V.closedTensorOrbits_of_boundedComponents fun m k => (V.tensorVariation m k).boundedComponents_of_boundedBoundary_cover hs (hc m k) rfl

theorem closedTensorOrbits_of_commonBoundary_covers (hc : ∀ m k, (V.tensorVariation m k).CommonBoundaryCover) : V.ClosedTensorOrbits :=
  V.closedTensorOrbits_of_boundedBoundary_covers hs fun m k => (hc m k).bounded rfl

theorem closedTransported_of_commonBoundary_covers (hc : ∀ m k, (V.tensorVariation m k).CommonBoundaryCover) : V.ClosedTransported :=
  V.closedTransported_of_tensorOrbits (V.closedTensorOrbits_of_commonBoundary_covers hs hc)

end ZilberPink.Coordinates.Variation
