import ZilberPink.ArcResolutionCount
import ZilberPink.ResolutionFace

/-!
# Bounded Hodge classes and transported groups on arbitrary smooth bases
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

theorem ArcResolution.resolves : ArcResolution.Resolves :=
  fun hF A ha => ComplexGerms.exists_punctured_lift hF A ha

namespace Variation
variable [IrreducibleSpace X] (V : Variation M r) (hs : M.Smooth)
include hs

theorem isClosed_classCount (hw : V.weight = 0) (K l : ℕ) : IsClosed {x | l ≤ V.classCount K x} :=
  V.isClosed_count_of_resolution hs ArcResolution.resolves hw K l

theorem hasBoundedComponents (hw : V.weight = 0) : V.HasBoundedComponents :=
  V.boundedComponents_of_resolution hs ArcResolution.resolves hw

theorem closedTensorOrbits : V.ClosedTensorOrbits :=
  V.closedTensorOrbits_of_boundedComponents fun m k => (V.tensorVariation m k).hasBoundedComponents hs rfl

theorem closedTransported : V.ClosedTransported :=
  V.closedTransported_of_tensorOrbits (V.closedTensorOrbits hs)

end Variation
end
end ZilberPink.Coordinates
