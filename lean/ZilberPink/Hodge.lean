import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import ZilberPink.Base

/-!
# A coordinate presentation of a polarized integral variation

Local markings trivialize a torsion-free lattice. A splitting frame
lists the Hodge summands at a point. Only the filtration is required to
admit a holomorphic frame. The transition from chart `j` to `i` acts
on column vectors on the left.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology

/-- A square matrix acting on column vectors. -/
abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℂ

variable {r : ℕ}

/-- Space spanned by the selected columns. -/
def columnSpace (B : Mat r) (indices : Set (Fin r)) : Set (Vec r) :=
  {v | ∃ u : Vec r, (∀ i ∉ indices, u i = 0) ∧ B.mulVec u = v}

/-- Hodge summand of type `(p, w-p)`. -/
def piece (label : Fin r → ℤ) (B : Mat r) (p : ℤ) : Set (Vec r) :=
  columnSpace B {i | label i = p}

/-- Descending Hodge filtration. -/
def step (label : Fin r → ℤ) (B : Mat r) (p : ℤ) : Set (Vec r) :=
  columnSpace B {i | p ≤ label i}

/-- Bilinear extension of a rational pairing. -/
noncomputable def pairing (Q : Matrix (Fin r) (Fin r) ℚ) (v w : Vec r) : ℂ :=
  ∑ i, ∑ j, (Q i j : ℂ) * v i * w j

/-- Real structure and the polarized Hodge–Riemann relations. We absorb
any conventional sign depending only on the weight into the pairing. -/
structure Polarized (w : ℤ) (label : Fin r → ℤ)
    (Q : Matrix (Fin r) (Fin r) ℚ) (B : Mat r) : Prop where
  basis : B.det ≠ 0
  nondegenerate : Q.det ≠ 0
  parity : ∀ i j, Q i j = (-1 : ℚ) ^ w * Q j i
  realForm : ∀ p v, v ∈ piece label B p → star v ∈ piece label B (w - p)
  orthogonal : ∀ p q v u, v ∈ piece label B p → u ∈ piece label B q → p + q ≠ w →
    pairing Q v u = 0
  positive : ∀ p v, v ∈ piece label B p → v ≠ 0 →
    0 < (Complex.I ^ (2 * p - w) * pairing Q v (star v)).re

/-- Directional differential, in the fixed marking. -/
noncomputable def tangent {d : ℕ} (B : Vec d → Mat r) (v : Vec d) : Mat r :=
  fun i j => fderiv ℂ (fun t => B t i j) 0 v

/-- Holomorphic filtration frame along a plot, with transversality
at the center. The pure splitting itself need not be holomorphic. -/
structure HorizontalFrame {d : ℕ} (label : Fin r → ℤ) (H B : Vec d → Mat r) : Prop where
  analytic : ∀ i j, AnalyticAt ℂ (fun t => B t i j) 0
  flags : ∀ᶠ t in 𝓝 (0 : Vec d), (B t).det ≠ 0 ∧ ∀ p, step label (B t) p = step label (H t) p
  horizontal : ∀ v j, (fun i => tangent B v i j) ∈ step label (B 0) (label j - 1)

variable {X : Type*} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)

/-- An atlas for a polarizable integral variation of pure Hodge structure.
An open patch is chosen at each point, so no bound on the number of patches
is imposed. Transition matrices go from the second chart to the first. -/
structure Variation (r : ℕ) where
  /-- Common weight. -/
  weight : ℤ
  /-- First Hodge index of each column. -/
  label : Fin r → ℤ
  /-- A classical open patch for each local marking. -/
  patch : X → Set X
  covers : ∀ x, x ∈ patch x
  openPatch : ∀ i x, x ∈ patch i → M.Near x (fun y => y ∈ patch i)
  /-- Integral change of basis. The cocycle identities give integral inverses. -/
  change : X → X → X → Matrix (Fin r) (Fin r) ℤ
  id_change : ∀ i x, x ∈ patch i → change i i x = 1
  cocycle : ∀ i j k x, x ∈ patch i → x ∈ patch j → x ∈ patch k →
    change i j x * change j k x = change i k x
  locallyConstant : ∀ i j x, x ∈ patch i → x ∈ patch j →
    M.Near x (fun y => change i j y = change i j x)
  /-- Matrix of the polarization in each flat marking. -/
  Q : X → Matrix (Fin r) (Fin r) ℚ
  /-- Pointwise splitting in the chosen marking. -/
  H : X → X → Mat r
  polarized : ∀ i x, x ∈ patch i → Polarized weight label (Q i) (H i x)
  isometry : ∀ i j x, x ∈ patch i → x ∈ patch j → ∀ v u,
    let T := (change i j x).map (Int.castRingHom ℂ)
    pairing (Q i) (T.mulVec v) (T.mulVec u) = pairing (Q j) v u
  compatibility : ∀ i j x, x ∈ patch i → x ∈ patch j → ∀ p,
    ((change i j x).map (Int.castRingHom ℂ)).mulVec '' piece label (H j x) p =
      piece label (H i x) p
  transversality : ∀ (i : X) (d : ℕ) (f : Vec d → X), M.Plot f →
    (∀ᶠ t in 𝓝 (0 : Vec d), f t ∈ patch i) →
    ∃ B, HorizontalFrame label (H i ∘ f) B

end ZilberPink.Coordinates
