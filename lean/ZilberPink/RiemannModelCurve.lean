import ZilberPink.RiemannModelRelations

/-!
# A smooth algebraic curve for the entire finite covering
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Sheets
variable {Ω : Type} [TopologicalSpace Ω] {P : Finset ℂ} {π : Ω → punctured P}
    (S : Sheets π)

open Coordinates Characters.Equation
namespace CoordinatesOn
variable {S} {n : ℕ} (F : S.CoordinatesOn n)

variable [ConnectedSpace Ω] [T2Space Ω]

theorem local_form (x : F.Space) : ∃ g : ℂ → Vec (n+1+1), AnalyticAt ℂ g (AffineLine.coord (F.toLine x)) ∧
    F.model.Near x (fun y => F.model.chart 0 y = g (AffineLine.coord (F.toLine y))) := by
  obtain ⟨g,hg,he⟩ := F.analytic_pos (F.origin x)
  refine ⟨fun t => Fin.cons 1 (g t),analyticAt_pi_iff.mpr ?_,?_⟩
  · intro k
    cases k using Fin.cases with
    | zero => exact analyticAt_const
    | succ j => exact analyticAt_pi_iff.mp hg j
  apply (F.model.eventually_point_iff x (fun u => F.model.chart 0 (F.model.value u) =
    Fin.cons 1 (g (AffineLine.coord (F.toLine (F.model.value u)))))).mp
  filter_upwards [(F.points.symm.continuous.tendsto (F.model.point x)).eventually he] with u hu
  rw [F.chart_value,hu]
  rfl

def projection : F.model.CurveProjection P where
  f := F.toLine
  regular := F.regular
  cover := F.covering
  onto := F.onto
  finite := F.finite
  j := 0
  coord_ne := Principal.nonzero _ _
  local_form := F.local_form
  param := MvPolynomial.X (Fin.succ 0)
  parameter := F.parameter
  relations := F.relations
  image := F.image
  monic := F.chart_monic

theorem irreducible : IrreducibleSpace F.Space := by
  let M := F.model
  letI : PreconnectedSpace M.Points := ⟨by
    rw [← F.points.surjective.range_eq]
    exact isPreconnected_range F.points.continuous⟩
  have hc := M.preconnectedSpace_points_iff.mp inferInstance
  exact (irreducibleSpace_def _).mpr ⟨⟨M.value (F.points (Classical.arbitrary Ω)),mem_univ _⟩,
    (F.projection.smooth.analyticCover hc).isPreirreducible⟩

def curve : ModelObj := by
  letI := F.irreducible
  exact ⟨F.Space,n+1+1,F.model,F.projection.smooth.smooth⟩

theorem projection_eq (x : Ω) :
    F.projection.regular.onPoints (F.points x) = AffineLine.classicalLine P (π x) := by
  change F.regular.onPoints (F.points x) = _
  rw [F.onPoints]
  simp only [Function.comp_apply,F.points.symm_apply_apply]

end CoordinatesOn

end Sheets

end
end ZilberPink.RiemannCover
