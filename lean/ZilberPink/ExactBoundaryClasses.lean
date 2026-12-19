import ZilberPink.UniformClassPower
import ZilberPink.ExactCover

/-!
# Algebraicity of bounded Hodge selections at a normal crossings boundary
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

namespace Variation

theorem boundedBoundary_of_exactCrossing {U : Set X} [IrreducibleSpace U] {ho : IsOpen U}
    (V : Variation (M.restrictOpen ho) r) (hw : V.weight = 0) (h : M.ExactCrossing U) :
    V.BoundedBoundary := by
  intro x hx
  obtain ⟨A⟩ := h.chart hx
  obtain ⟨P⟩ := V.powerCusp_chart A
  exact ⟨A,P,P.bounded hw A.positive⟩

variable (V : Variation M r)

theorem boundedBoundaryCover_of_exact (hc : M.HasExactCrossingCover) (hw : V.weight = 0) :
    V.BoundedBoundaryCover := by
  obtain ⟨B,U,ho,hU,f,hf,hk,hd,hb⟩ := hc
  exact ⟨B,U,ho,hU,f,hf,hk,hd,(V.pullback hf).boundedBoundary_of_exactCrossing hw hb⟩

variable [IrreducibleSpace X] (hs : M.Smooth) (hc : M.HasExactCrossingCover)
include hs hc

theorem boundedComponents_of_exact (hw : V.weight = 0) : V.HasBoundedComponents :=
  V.boundedComponents_of_boundedBoundary_cover hs (V.boundedBoundaryCover_of_exact hc hw) hw

theorem closedTensorOrbits_of_exact : V.ClosedTensorOrbits :=
  V.closedTensorOrbits_of_boundedBoundary_covers hs
    fun m k => (V.tensorVariation m k).boundedBoundaryCover_of_exact hc rfl

theorem closedTransported_of_exact : V.ClosedTransported :=
  V.closedTransported_of_tensorOrbits (V.closedTensorOrbits_of_exact hs hc)

end Variation
end
end ZilberPink.Coordinates
