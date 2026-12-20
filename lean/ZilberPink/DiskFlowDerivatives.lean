import ZilberPink.DiskFlowGenerated

/-!
# Horizontal equations make the algebra of coefficient germs stable under differentiation
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

namespace DifferentialTests

open MvPolynomial
variable {Y I : Type} {L : I → Y → ℂ → ℂ} {x : ℂ} {u v : Y → ℂ → ℂ}

structure Stable (L : I → Y → ℂ → ℂ) (x : ℂ) : Prop where
  analytic : ∀ i y, AnalyticAt ℂ (L i y) x
  diff : ∀ i, Generated L x (fun y => deriv (L i y))

variable (hl : Stable L x)
include hl

theorem Generated.diff (h : Generated L x u) : Generated L x (fun y => deriv (u y)) := by
  induction h with
  | known h => exact .known h.deriv
  | coord i => exact hl.diff i
  | add h k ih ik =>
    refine (ih.add ik).congr fun y => ?_
    filter_upwards [(h.analytic hl.analytic y).eventually_analyticAt,
      (k.analytic hl.analytic y).eventually_analyticAt] with t ht kt
    exact (ht.differentiableAt.hasDerivAt.add kt.differentiableAt.hasDerivAt).deriv.symm
  | sub h k ih ik =>
    refine (ih.sub ik).congr fun y => ?_
    filter_upwards [(h.analytic hl.analytic y).eventually_analyticAt,
      (k.analytic hl.analytic y).eventually_analyticAt] with t ht kt
    exact (ht.differentiableAt.hasDerivAt.sub kt.differentiableAt.hasDerivAt).deriv.symm
  | mul h k ih ik =>
    refine ((ih.mul k).add (h.mul ik)).congr fun y => ?_
    filter_upwards [(h.analytic hl.analytic y).eventually_analyticAt,
      (k.analytic hl.analytic y).eventually_analyticAt] with t ht kt
    exact (ht.differentiableAt.hasDerivAt.fun_mul kt.differentiableAt.hasDerivAt).deriv.symm
  | congr _ he ih => exact ih.congr fun y => (he y).deriv

theorem Generated.iterate (h : Generated L x u) (k : ℕ) : Generated L x (fun y => iteratedDeriv k (u y)) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ k ih => simpa only [iteratedDeriv_succ] using ih.diff hl

end DifferentialTests

end FilteredLine
end
end ZilberPink.Fuchsian
