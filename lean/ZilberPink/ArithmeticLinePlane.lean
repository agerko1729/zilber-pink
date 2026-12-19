import ZilberPink.RiemannArithmeticParameter
import ZilberPink.ZVPaths
import ZilberPink.CoverFiberInjection
import ZilberPink.AACSmooth

/-!
# The completed fundamental group in the two presentations of a punctured line
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffineLine

open RiemannCover PathCover Trace

variable {P : Finset ℂ} (x : Space P)

def planePoint : punctured P := (classicalLine P).symm ((model P).point x)

def planeLoops : (model P).Loops x →* RiemannCover.Loops (planePoint x) :=
  FundamentalGroup.map ⟨(classicalLine P).symm,(classicalLine P).symm.continuous⟩ _

theorem planeLoops_bijective : Bijective (planeLoops x) :=
  bijective_loops (TraceBound.base_hasBasis (smooth P)) (hasBasis_of_isOpen (isOpen_punctured P))
    (classicalLine P).symm _

def planeEquiv : (model P).LoopCompletion x ≃* Completed (planePoint x) :=
  MulEquiv.ofBijective (completedMap (planeLoops x)) ⟨completedMap_injective_of_finiteIndex _
    (planeLoops_bijective x).1 (by rw [MonoidHom.range_eq_top.mpr (planeLoops_bijective x).2]; infer_instance),
    completedMap_surjective _ (planeLoops_bijective x).2⟩

theorem planeEquiv_continuous : Continuous (planeEquiv x) := completedMap_continuous _

theorem planeEquiv_symm_continuous : Continuous (planeEquiv x).symm :=
  (Continuous.homeoOfEquivCompactToT2 (f := (planeEquiv x).toEquiv) (planeEquiv_continuous x)).symm.continuous

end AffineLine

open Trace

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} (G : M.CurveProjection P) (x : X)

theorem ProjectiveModel.CurveProjection.planeEquiv_completed (y : M.LoopCompletion x) :
    AffineLine.planeEquiv (G.f x) (G.regular.completed x y) = G.planeCompletion x y := by
  apply completed_ext ((AffineLine.planeEquiv_continuous (G.f x)).comp (completedMap_continuous _))
    (completedMap_continuous _) _ y
  intro a
  change completedMap _ (completedMap _ (eta _ a)) = completedMap _ (eta _ a)
  simp only [completedMap_eta]
  congr 1
  exact (DFunLike.congr_fun (PathCover.loops_comp
    ⟨(AffineLine.classicalLine P).symm,(AffineLine.classicalLine P).symm.continuous⟩ G.regular.onPoints (M.point x)) a).symm

end
end ZilberPink.Coordinates
