import ZilberPink.PeriodSymmetryGroup
import ZilberPink.IntegralPresentation
import ZilberPink.AVBased
import ZilberPink.DomainCurves

/-!
# A reference marking represents the chosen level in every chart
-/

namespace ZilberPink.Coordinates.PeriodSymmetry

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open Variation
variable {T X : Type} [TopologicalSpace T] [TopologicalSpace X] [IrreducibleSpace X]
    {n m : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m} {V : Variation M r}
    {z : X} {Γ : Subgroup (RationalChange r)} {hΓ : V.monodromyGroup z ≤ Γ}

def here (V : Variation M r) {i x : X} (hi : x ∈ V.patch i) : InvertibleFrame r :=
  ⟨V.H i x,(V.polarized i x hi).basis⟩

structure Marked (V : Variation M r) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ) : Prop where
  constant : ∀ i, V.Q i = V.Q z
  isometry : Γ ≤ isometries (V.Q z)
  integral : ∀ e ∈ Γ, e.integral
  overlap : ∀ {i j x} (hi : x ∈ V.patch i) (hj : x ∈ V.patch j), V.transition hi hj ∈ Γ
  period : ∀ x, V.chosenPeriodMap hΓ x = flagClass V.label Γ (here V (V.covers x))

theorem Marked.chart (h : Marked V hΓ) {x i} (hi : x ∈ V.patch i) :
    V.chosenPeriodMap hΓ x = flagClass V.label Γ (here V hi) := by
  rw [h.period x,flagClass_eq_iff]
  exact ⟨_,h.overlap hi (V.covers x),fun p => (V.transition_step hi (V.covers x) p).symm⟩
end
end ZilberPink.Coordinates.PeriodSymmetry
