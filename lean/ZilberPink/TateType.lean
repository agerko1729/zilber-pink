import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import ZilberPink.Conjecture

/-!
# The single Hodge type case

Columns of a common type give a scalar torus in every marking. No
assumption that the monodromy is trivial is needed.
-/

namespace ZilberPink.Coordinates

variable {r : ℕ}

theorem scalar_torus (w p : ℤ) (label : Fin r → ℤ) (hu : ∀ i, label i = p)
    (B : Mat r) (hB : B.det ≠ 0) :
    hodgeTorus w label B =
      {g | ∃ z : ℂ, z ≠ 0 ∧ g = (z ^ p * (star z) ^ (w - p)) • (1 : Mat r)} := by
  have unitB : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  ext g
  constructor
  · rintro ⟨z, hz, h⟩
    let c := z ^ p * (star z) ^ (w - p)
    have heq : g * B = (c • (1 : Mat r)) * B := by
      rw [Matrix.smul_mul, Matrix.one_mul]
      ext i j
      rw [h i j, hu j]
      change B i j * z ^ p * (star z) ^ (w - p) = c * B i j
      rw [mul_assoc, mul_comm (B i j)]
    refine ⟨z, hz, ?_⟩
    have he := congrArg (fun a : Mat r => a * B⁻¹) heq
    simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv B unitB, Matrix.mul_one] using he
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z, hz, fun i j => ?_⟩
    rw [Matrix.smul_mul, Matrix.one_mul, hu j]
    change (z ^ p * (star z) ^ (w - p)) * B i j = B i j * z ^ p * (star z) ^ (w - p)
    rw [mul_assoc (B i j), mul_comm (B i j)]

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
  {n : ℕ} {M : ProjectiveModel X n}

/-- Finiteness for a single Hodge type, even on a nonclosed second input. -/
theorem conclusion_of_one_type (V : Variation M r) (hs : M.Smooth) (p : ℤ)
    (hu : ∀ j, V.label j = p) (A : Set X) : LocusConclusion V.data A := by
  apply conclusion_of_constant_point_tests V hs _ A
  intro x y k h
  have ht : hodgeTorus V.weight V.label (V.H x x) = hodgeTorus V.weight V.label (V.H y y) :=
    (scalar_torus _ _ _ hu _ (V.polarized x x (V.covers x)).basis).trans
      (scalar_torus _ _ _ hu _ (V.polarized y y (V.covers y)).basis).symm
  unfold pointGroup at *
  rwa [ht] at h

/-- Rank one needs no extra arithmetic or geometric hypotheses. -/
theorem conclusion_rank_one (V : Variation M 1) (hs : M.Smooth) (A : Set X) :
    LocusConclusion V.data A :=
  conclusion_of_one_type V hs (V.label 0)
    (fun i => congrArg V.label (Subsingleton.elim i 0)) A

end ZilberPink.Coordinates
