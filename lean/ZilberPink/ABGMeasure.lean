import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Hom.Defs

/-!
# Laws for measurements on finite bands

The kernel inequality is requested for families of admissible
row tests which separate jointly. The grade inequality bounds
the sum of the evaluation measurements in each packet by the
measurement of its full pushforward.
-/

namespace ZilberPink.DyadicOrbit

noncomputable section

variable {b q : ℕ} {X Y : Fin b → Type} [∀ j, AddCommGroup (X j)] [∀ j, AddCommGroup (Y j)]

structure Measurements (q : ℕ) (X Y : Fin b → Type) [∀ j, AddCommGroup (X j)] [∀ j, AddCommGroup (Y j)] where
  source : ℝ
  push : ∀ j, (X j →+ Y j) → ℝ
  admissible : ∀ j, Set (X j →+ Y j)
  kernel : ∀ f : Fin q → ∀ j, X j →+ Y j, (∀ i j, f i j ∈ admissible j) →
    (∀ j, Function.Injective (fun x : X j => fun i => f i j x)) → source ≤ ∑ i, ∑ j, push j (f i j)
  evaluation : Fin q → Fin b → ℝ
  target : Fin q → ℝ
  grade : ∀ i, ∑ j, evaluation i j ≤ target i

/-- Bounds from arithmetic estimates in the chosen normalization.
They are independent of the kernel and grade laws. -/
structure SizeBounds (M : Measurements q X Y) (d w : ℕ) (C length : ℝ) where
  endpoint : ℝ
  shift : ℝ
  indexTerm : ℝ
  nonneg : 0 ≤ indexTerm
  lower : 2 * (endpoint + shift) * q - 4 * C * d * q + 2 * length * w -
    2 * (shift * q - indexTerm) ≤ M.source
  upper : ∀ i, M.target i ≤ 2 * endpoint + 4 * C * d

end
end ZilberPink.DyadicOrbit
