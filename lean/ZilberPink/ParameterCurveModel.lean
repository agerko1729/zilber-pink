import ZilberPink.ParameterAffinePoints
import ZilberPink.ParameterRootAlgebraic
import ZilberPink.AAGSmooth
import ZilberPink.SmoothMarkedDescent
import ZilberPink.DominatingPlots

/-!
# A smooth irreducible algebraic curve for the component of a root cover
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

namespace Equation

open Coordinates PathCover
namespace System
variable {P : Finset ℂ} {n : ℕ} (S : System P n) (b : S.graph)

abbrev Space := Principal.Space (S.componentPrime b) (cut n P)
abbrev model := Principal.model (S.componentPrime b) (cut n P)

def points : S.Curve b ≃ₜ (S.model b).Points :=
  (S.principalEquiv b).trans (Principal.points _ _)

theorem chart_points (x : S.Curve b) :
    (S.model b).chart 0 ((S.model b).value (S.points b x)) = Fin.cons 1 (S.position b x) :=
  Principal.chart_points _ _ _

def parameter := (Subtype.val : punctured P → ℂ) ∘ S.toLine b ∘ (S.points b).symm

theorem chart_value (u : (S.model b).Points) :
    (S.model b).chart 0 ((S.model b).value u) = Fin.cons 1 (S.position b ((S.points b).symm u)) := by
  rw [← S.chart_points,(S.points b).apply_symm_apply]

theorem smooth_dim : (S.model b).SmoothOfDim 1 := by
  let T := S.parameter b
  have hc : Continuous T := continuous_subtype_val.comp ((S.component b).1.continuous.comp (S.points b).symm.continuous)
  have ho : IsOpenMap T := (isOpen_punctured P).isOpenMap_subtype_val.comp
    ((S.component b).1.isOpenMap.comp (S.points b).symm.isOpenMap)
  apply (S.model b).smooth_curve_of_open_germs ho hc (Principal.nonzero _ _) (MvPolynomial.X (Fin.succ 0))
  · intro u
    rw [MvPolynomial.eval_X,S.chart_value]
    rfl
  intro u
  obtain ⟨g,hg,h⟩ := S.analytic_position b ((S.points b).symm u)
  refine ⟨fun t => Fin.cons 1 (g t),analyticAt_pi_iff.mpr ?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact analyticAt_const
    | succ k => exact analyticAt_pi_iff.mp hg k
  filter_upwards [((S.points b).symm.continuous.tendsto u).eventually h] with v hv
  rw [S.chart_value,hv]
  rfl

instance : IrreducibleSpace (S.Space b) := by
  let M := S.model b
  letI : PreconnectedSpace M.Points := ⟨by
    rw [← (S.points b).surjective.range_eq]
    exact isPreconnected_range (S.points b).continuous⟩
  have hc := M.preconnectedSpace_points_iff.mp inferInstance
  exact (irreducibleSpace_def _).mpr ⟨⟨M.value (S.points b (S.center b)),mem_univ _⟩,
    ((S.smooth_dim b).analyticCover hc).isPreirreducible⟩

theorem dimension : sdim (whole (S.Space b)) = 1 := by
  rw [sdim,← (S.smooth_dim b).eq_height]
  rfl

def curveModel : ModelObj := ⟨S.Space b,n+1+1,S.model b,(S.smooth_dim b).smooth⟩

end System
end Equation
end
end ZilberPink.Energy.Characters
