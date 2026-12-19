import ZilberPink.ADHCount
import ZilberPink.ADHPrincipal
import ZilberPink.ADHTensor
import ZilberPink.AlgebraicTransport

/-!
# Algebraic images of bounded Hodge classes in period rank at most one

The count thresholds are locally principal on plots, and stabilize
on punctured disks. The algebraicity criterion and count strata
then give the assertion for every selection invariant under class
steps. Apply it to the weight-zero tensor variations to obtain
closedness of transported loci in arbitrary weight.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (hp : V.data.p (whole X) ≤ 1)

include hp

theorem principal_classCount_one (hw : V.weight = 0) (K l : ℕ) :
    M.PlotPrincipal {x | l ≤ V.classCount K x} := by
  intro d g hg
  exact V.exists_classCount_equation hw hp hg (Eventually.of_forall fun _ => mem_univ _) K l

include hs

theorem isClosed_classCount_one (hw : V.weight = 0) (K l : ℕ) :
    IsClosed {x | l ≤ V.classCount K x} :=
  V.isClosed_classCount_of_principal hw K hs.2 (V.principal_classCount_one hp hw K l)

theorem boundedComponents_one (hw : V.weight = 0) : V.HasBoundedComponents :=
  V.boundedComponents_of_closed_counts hw hs.2 (V.isClosed_classCount_one hs hp hw)

theorem closedTensorOrbits_one : V.ClosedTensorOrbits :=
  V.closedTensorOrbits_of_boundedComponents fun m k =>
    (V.tensorVariation m k).boundedComponents_one hs ((V.period_tensorVariation_le m k _).trans hp) rfl

theorem closedTransported_one : V.ClosedTransported :=
  V.closedTransported_of_tensorOrbits (V.closedTensorOrbits_one hs hp)

end ZilberPink.Coordinates.Variation
