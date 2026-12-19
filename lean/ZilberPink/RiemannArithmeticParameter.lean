import ZilberPink.AAIPi
import ZilberPink.AALCurveProjection
import ZilberPink.RiemannArithmeticIndex
import ZilberPink.RiemannArithmeticLoops

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection

open RiemannCover Function Set PathCover
open scoped Topology
noncomputable section
variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} (G : M.CurveProjection P)

def planeMap : C(M.Points,punctured P) :=
  ⟨(AffineLine.classicalLine P).symm ∘ G.regular.onPoints,
    (AffineLine.classicalLine P).symm.continuous.comp G.regular.onPoints.continuous⟩

theorem planeCover : IsCoveringMap G.planeMap := G.cover.homeomorph_comp _

theorem plane_finite (z : punctured P) : (G.planeMap ⁻¹' {z}).Finite := by
  refine (G.finite (AffineLine.classicalLine P z)).subset fun t ht => ?_
  exact (AffineLine.classicalLine P).symm_apply_eq.mp ht

def planePoint (x : X) : punctured P := G.planeMap (M.point x)

abbrev planeLoops (x : X) : M.Loops x →* RiemannCover.Loops (G.planePoint x) :=
  FundamentalGroup.map G.planeMap (M.point x)

theorem planeLoops_injective (x : X) : Injective (G.planeLoops x) :=
  G.planeCover.injective_path_homotopic_map (M.point x) (M.point x)

theorem planeLoops_finiteIndex (x : X) : (G.planeLoops x).range.FiniteIndex :=
  finite_index_of_finite_fiber G.planeCover (M.point x) (G.plane_finite _)

abbrev planeCompletion (x : X) : M.LoopCompletion x →* Completed (G.planePoint x) :=
  Trace.completedMap (G.planeLoops x)

theorem planeCompletion_injective (x : X) : Injective (G.planeCompletion x) :=
  Trace.completedMap_injective_of_finiteIndex _ (G.planeLoops_injective x) (G.planeLoops_finiteIndex x)

theorem isOpen_planeCompletion_range (x : X) : IsOpen ((G.planeCompletion x).range : Set (Completed (G.planePoint x))) :=
  Trace.isOpen_completedMap_range _ (G.planeLoops_finiteIndex x)

theorem Arithmetic.planePoint_algebraic {G : M.CurveProjection P} (h : G.Arithmetic)
    {x : X} (hx : M.AlgebraicPoint x) : IsAlgebraic ℚ (G.planePoint x).val := (h.algebraicPoint_iff x).mp hx

end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection
