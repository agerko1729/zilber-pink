import ZilberPink.GOTransport
import ZilberPink.YPLine

/-!
# Polynomial projections to punctured lines

The relative affine equations describe the entire curve in one
standard chart. Each chart coordinate satisfies a monic equation
over the polynomial ring in the parameter. The covering and its
local holomorphic inverses are also recorded.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set

variable {T : Type} [TopologicalSpace T] {n : ℕ} (N : ProjectiveModel T n)

structure CurveProjection (P : Finset ℂ) where
  f : T → AffineLine.Space P
  regular : N.RegularInCharts (AffineLine.model P) f
  cover : IsCoveringMap regular.onPoints
  onto : Function.Surjective regular.onPoints
  finite : ∀ z, (regular.onPoints ⁻¹' {z}).Finite
  j : Fin n
  coord_ne : ∀ x, N.rep x j ≠ 0
  local_form : ∀ x : T, ∃ b : ℂ → Vec n, AnalyticAt ℂ b (AffineLine.coord (f x)) ∧
    N.Near x (fun y => N.chart j y = b (AffineLine.coord (f y)))
  param : MvPolynomial (Fin n) ℂ
  parameter : ∀ x, MvPolynomial.eval (N.chart j x) param = AffineLine.coord (f x)
  relations : Set (MvPolynomial (Fin n) ℂ)
  image : ∀ v, v ∈ range (N.chart j) ↔
    (∀ p ∈ relations, MvPolynomial.eval v p = 0) ∧ MvPolynomial.eval v param ∉ P
  monic : ∀ i, ∃ q : Polynomial (Polynomial ℂ), q.Monic ∧
    ∀ x, q.eval₂ (Polynomial.evalRingHom (AffineLine.coord (f x))) (N.chart j x i) = 0

end ZilberPink.Coordinates.ProjectiveModel
