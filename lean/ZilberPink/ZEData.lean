import ZilberPink.YXSheet
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Two local sections for an end of the punctured plane

On one overlap component the sections agree. On the
other they differ by the deck map indexed by the
peripheral element. The angular parameter interpolates
between the two constant values inside the second sector.
-/

namespace ZilberPink.Energy.Hermitian

open Set

variable {F Ω : Type*} [TopologicalSpace Ω]

structure EndSheets (X : FlatCover F Ω) (p : ℂ) (U : Set ℂ) where
  S : Sheet X
  T : Sheet X
  a : F
  cover : S.region ∪ T.region = U
  simpleS : IsSimplyConnected S.region
  simpleT : IsSimplyConnected T.region
  v : ℂ → ℝ
  B : ℝ
  pos : 0 < B
  smooth : ∀ z ∈ T.region, ContDiffAt ℝ 1 v z
  bounds : ∀ z ∈ T.region, v z ∈ Icc 0 1 ∧ ‖fderiv ℝ v z‖ ≤ B / ‖z - p‖
  overlap : ∀ z ∈ S.region ∩ T.region,
    (v z = 0 ∧ T.lift z = S.lift z) ∨ (v z = 1 ∧ T.lift z = X.deck a (S.lift z))

def finiteEnd (p : ℂ) (R : ℝ) : Set ℂ := {z | 0 < ‖z - p‖ ∧ ‖z - p‖ < R}

def infinityEnd (R : ℝ) : Set ℂ := {z | R < ‖z‖}

end ZilberPink.Energy.Hermitian
