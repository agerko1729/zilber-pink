import ZilberPink.ParameterImageCurve

/-!
# Continuing a map from a root germ into a closed affine chart
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

open Coordinates
namespace System
variable {P : Finset ℂ} {n : ℕ} (S : System P n) (b : S.graph)

/-- A chart specified by polynomial equations, including the normalization coordinate. -/
structure ClosedChart (B : ModelObj) where
  j : Fin B.n
  equations : Set (MvPolynomial (Fin B.n) ℂ)
  description : ∀ y, (∃ x, B.M.rep x j ≠ 0 ∧ B.M.chart j x = y) ↔
    ∀ p ∈ equations, MvPolynomial.eval y p = 0

variable {B : ModelObj} (C : ClosedChart B)
    (f : Fin B.n → MvPolynomial (Fin (n+1)) ℂ)

def evaluate (u : Vec (n+1)) : Vec B.n := fun j => MvPolynomial.eval u (f j)

theorem chart_continuation
    (h : ∀ᶠ u in 𝓝 (S.center b), ∃ x, B.M.rep x C.j ≠ 0 ∧ B.M.chart C.j x = evaluate f (S.position b u)) :
    ∀ u, ∃ x, B.M.rep x C.j ≠ 0 ∧ B.M.chart C.j x = evaluate f (S.position b u) := by
  intro u
  apply (C.description _).mpr
  intro p hp
  let g := fun v => MvPolynomial.eval (evaluate f v) p
  have ha (v) : AnalyticAt ℂ g v := by
    apply AnalyticAt.aeval_mvPolynomial
    intro i
    exact AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) (f i)
  exact S.identity b ha (h.mono fun _ hy => (C.description _).mp hy p hp) u

/-- The reconstructed map is regular on the entire connected component. -/
theorem exists_chart_map
    (h : ∀ᶠ u in 𝓝 (S.center b), ∃ x, B.M.rep x C.j ≠ 0 ∧ B.M.chart C.j x = evaluate f (S.position b u)) :
    ∃ g : (S.curveModel b).X → B.X, (S.curveModel b).M.RegularInCharts B.M g ∧
      ∀ u, let x := g ((S.model b).value (S.points b u))
        B.M.rep x C.j ≠ 0 ∧ B.M.chart C.j x = evaluate f (S.position b u) := by
  choose a ha he using S.chart_continuation b C f h
  let j := fun z => (S.points b).symm ((S.model b).point z)
  refine ⟨a ∘ j,?_,?_⟩
  · change (S.model b).RegularInCharts B.M (a ∘ j)
    intro y
    refine ⟨univ,0,C.j,fun k => MvPolynomial.rename Fin.succ (f k),fun _ => 1,
      isOpen_univ,mem_univ _,fun z _ => ⟨Principal.nonzero _ _ z,ha _,fun k => ?_⟩⟩
    have hz : (S.model b).chart 0 z = Fin.cons 1 (S.position b (j z)) :=
      S.chart_value b ((S.model b).point z)
    simp only [Function.comp_apply,he,hz,MvPolynomial.eval_rename,map_one,ne_eq,one_ne_zero,
      not_false_eq_true,true_and,div_one]
    rfl
  intro u
  have hu : j ((S.model b).value (S.points b u)) = u := (S.points b).symm_apply_apply u
  change B.M.rep (a _) _ ≠ 0 ∧ B.M.chart _ (a _) = _
  rw [hu]
  exact ⟨ha u,he u⟩

end System

end Equation

end
end ZilberPink.Energy.Characters
