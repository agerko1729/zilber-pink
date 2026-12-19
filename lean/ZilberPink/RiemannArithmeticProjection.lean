import ZilberPink.RiemannArithmeticGalois
import ZilberPink.RiemannArithmeticParameter
import ZilberPink.RiemannArithmeticRestriction

namespace ZilberPink

open RiemannCover Function Set
open scoped Topology
noncomputable section

variable {P : Finset ℂ}

theorem RiemannCover.compactSpace_galoisGroup {z : PathCover.punctured P}
    (hP : ∀ a ∈ P, IsAlgebraic ℚ a) (hz : IsAlgebraic ℚ z.val) : CompactSpace (RiemannCover.galoisGroup z) := by
  haveI : IsAlgClosure ℚ Kbar := algebraicClosure.isAlgClosure ℚ ℂ
  haveI : IsGalois ℚ Kbar := ⟨⟩
  exact isCompact_iff_compactSpace.mp ((galoisGroup z).isClosed_of_isOpen (isOpen_galoisGroup hP hz)).isCompact

namespace Coordinates.ProjectiveModel.CurveProjection.Arithmetic

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {G : M.CurveProjection P} (h : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)

/-- Stabilizer of the image of the based profinite fundamental group. -/
def galoisGroup : Subgroup (RiemannCover.galoisGroup (G.planePoint x)) :=
  Trace.rangeStabilizer (RiemannCover.galoisAction h.punctures (h.planePoint_algebraic hx)) (G.planeCompletion x)

theorem isOpen_galoisGroup : IsOpen (h.galoisGroup hx : Set (RiemannCover.galoisGroup (G.planePoint x))) :=
  Trace.RangeStabilizer.isOpen (RiemannCover.continuous_galoisAction h.punctures (h.planePoint_algebraic hx))
    (Trace.completedMap_continuous _) (G.isOpen_planeCompletion_range x)

theorem finiteIndex_galoisGroup : (h.galoisGroup hx).FiniteIndex := by
  haveI := RiemannCover.compactSpace_galoisGroup h.punctures (h.planePoint_algebraic hx)
  haveI := (h.galoisGroup hx).quotient_finite_of_isOpen (h.isOpen_galoisGroup hx)
  exact Subgroup.finiteIndex_of_finite_quotient

theorem compactSpace_galoisGroup : CompactSpace (h.galoisGroup hx) := by
  haveI := RiemannCover.compactSpace_galoisGroup h.punctures (h.planePoint_algebraic hx)
  exact isCompact_iff_compactSpace.mp ((h.galoisGroup hx).isClosed_of_isOpen (h.isOpen_galoisGroup hx)).isCompact

def galoisAction : h.galoisGroup hx →* MulAut (M.LoopCompletion x) :=
  Trace.RangeStabilizer.action _ _ (G.planeCompletion_injective x)

theorem galoisAction_val (g : h.galoisGroup hx) (a : M.LoopCompletion x) :
    G.planeCompletion x (h.galoisAction hx g a) =
      RiemannCover.galoisAction h.punctures (h.planePoint_algebraic hx) g.val (G.planeCompletion x a) :=
  Trace.RangeStabilizer.action_val _ _ _ g a

theorem continuous_galoisAction :
    Continuous (fun t : h.galoisGroup hx × M.LoopCompletion x => h.galoisAction hx t.1 t.2) :=
  Trace.RangeStabilizer.continuous_action (RiemannCover.continuous_galoisAction h.punctures
    (h.planePoint_algebraic hx)) (Trace.completedMap_continuous _) (G.planeCompletion_injective x)

theorem continuous_galoisAction_apply (g : h.galoisGroup hx) : Continuous (h.galoisAction hx g) :=
  (h.continuous_galoisAction hx).comp (f := fun a : M.LoopCompletion x => (g,a)) (continuous_const.prodMk continuous_id)

end Coordinates.ProjectiveModel.CurveProjection.Arithmetic
end
end ZilberPink
