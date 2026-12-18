import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import ZilberPink.Subvariety

/-!
# Complex quasi-projective bases in coordinates

We distinguish closed algebraic subsets from Euclidean neighborhoods.
Representatives of projective coordinates need not vary continuously.
All analytic conditions use ratios.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology

/-- Complex coordinate space. -/
abbrev Vec (n : ℕ) := Fin n → ℂ

/-- A complex polynomial zero locus invariant under nonzero dilations. -/
def AlgebraicCone {n : ℕ} (C : Set (Vec n)) : Prop :=
  (∃ eqns : Set (MvPolynomial (Fin n) ℂ), C = {v | ∀ f ∈ eqns, MvPolynomial.eval v f = 0}) ∧
  ∀ v ∈ C, ∀ a : ℂ, a ≠ 0 → a • v ∈ C

/-- A locally closed embedding in complex projective space, given on
points, with precisely the induced relative Zariski topology. -/
structure ProjectiveModel (X : Type*) [TopologicalSpace X] (n : ℕ) where
  /-- One representative per point. -/
  rep : X → Vec n
  nonzero : ∀ x, rep x ≠ 0
  injective : ∀ x y (a : ℂ), a ≠ 0 → rep x = a • rep y → x = y
  locallyClosed : ∃ C D : Set (Vec n), AlgebraicCone C ∧ AlgebraicCone D ∧
    ∀ v ≠ 0, v ∈ C \ D ↔ ∃ x, ∃ a : ℂ, a ≠ 0 ∧ v = a • rep x
  closed_iff : ∀ A : Set X, IsClosed A ↔ ∃ C, AlgebraicCone C ∧ A = rep ⁻¹' C

variable {X : Type*} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)

namespace ProjectiveModel

/-- The entry at `j` is one on the corresponding standard open. -/
noncomputable def chart (j : Fin n) (x : X) : Vec n :=
  fun i => M.rep x i / M.rep x j

/-- Neighborhood for the classical topology. -/
def Near (x : X) (P : X → Prop) : Prop :=
  ∃ j, M.rep x j ≠ 0 ∧ ∃ U ∈ 𝓝 (M.chart j x),
    ∀ y, M.rep y j ≠ 0 → M.chart j y ∈ U → P y

/-- A germ of a holomorphic map into the base. -/
def Plot {d : ℕ} (f : Vec d → X) : Prop :=
  ∃ j, (∀ᶠ t in 𝓝 (0 : Vec d), M.rep (f t) j ≠ 0) ∧
    AnalyticAt ℂ (M.chart j ∘ f) 0

/-- Classical smoothness of dimension `d`. In a standard affine chart,
a coordinate projection on the base admits a local holomorphic inverse. -/
def SmoothOfDim (d : ℕ) : Prop :=
  ∀ x, ∃ j, M.rep x j ≠ 0 ∧ ∃ idx : Fin d → Fin n, ∃ s : Vec d → Vec n,
    let pr := fun v : Vec n => v ∘ idx
    let u := pr (M.chart j x)
    AnalyticAt ℂ s u ∧
    (∀ᶠ t in 𝓝 u, pr (s t) = t ∧ ∃ y, M.rep y j ≠ 0 ∧ M.chart j y = s t) ∧
    M.Near x (fun y => M.rep y j ≠ 0 ∧ s (pr (M.chart j y)) = M.chart j y)

/-- Finite-dimensional smooth base used in the coordinate conjecture. -/
def Smooth [IrreducibleSpace X] : Prop :=
  Order.height (whole X) < ⊤ ∧ M.SmoothOfDim (Order.height (whole X)).toNat

end ProjectiveModel
end ZilberPink.Coordinates
