import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import ZilberPink.Conjecture

/-!
# Rationality and minimality of the point group

Nonsingularity of the splitting frame guarantees the family of
rational algebraic subgroups containing the torus is nonempty.
Its intersection is again a rational algebraic subgroup.
-/

namespace ZilberPink.Coordinates

variable {r : ℕ}

theorem rational_GL : RationalGroup {g : Mat r | g.det ≠ 0} where
  equations := ⟨∅, by ext; simp⟩
  one_mem := by simp
  mul_mem g hg h hh := by
    change (g * h).det ≠ 0
    rw [Matrix.det_mul]
    exact mul_ne_zero hg hh
  inverse_mem g hg := by
    have hu := isUnit_iff_ne_zero.mpr (show g.det ≠ 0 from hg)
    exact ⟨g⁻¹, isUnit_iff_ne_zero.mp (g.isUnit_nonsing_inv_det hu),
      g.mul_nonsing_inv hu, g.nonsing_inv_mul hu⟩

variable (w : ℤ) (a : Fin r → ℤ) (B : Mat r)

theorem torus_invertible (hB : B.det ≠ 0) :
    hodgeTorus w a B ⊆ {g : Mat r | g.det ≠ 0} := by
  rintro g ⟨z, hz, he⟩
  let t := fun i => z ^ a i * (star z) ^ (w - a i)
  have ht : ∀ i, t i ≠ 0 := by
    intro i
    exact mul_ne_zero (zpow_ne_zero _ hz) (zpow_ne_zero _ (by simpa using hz))
  have heq : g * B = B * Matrix.diagonal t := by
    ext i j
    rw [he, Matrix.mul_diagonal, mul_assoc]
  have hprod : (g * B).det ≠ 0 := by
    rw [heq, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero hB (Finset.prod_ne_zero_iff.mpr (fun i _ => ht i))
  change g.det ≠ 0
  intro hzero
  apply hprod
  rw [Matrix.det_mul, hzero, zero_mul]

theorem torus_le_pointGroup : hodgeTorus w a B ⊆ pointGroup w a B :=
  fun _ hg _ _ h => h hg

theorem pointGroup_le {S : Set (Mat r)} (hS : RationalGroup S) (ht : hodgeTorus w a B ⊆ S) :
    pointGroup w a B ⊆ S := fun _ hg => hg S hS ht

theorem rational_pointGroup (hB : B.det ≠ 0) : RationalGroup (pointGroup w a B) := by
  have inv : ∀ g ∈ pointGroup w a B, g.det ≠ 0 :=
    fun _ hg => hg _ rational_GL (torus_invertible w a B hB)
  constructor
  · let R : Set (MvPolynomial (Fin r × Fin r) ℚ) :=
      {f | ∀ g ∈ pointGroup w a B,
        MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun ij => g ij.1 ij.2) f = 0}
    refine ⟨R, Set.Subset.antisymm ?_ ?_⟩
    · exact fun g hg => ⟨inv g hg, fun _ hf => hf g hg⟩
    · rintro g ⟨hdet, he⟩ S hS ht
      obtain ⟨E, heq⟩ := hS.equations
      rw [heq]
      refine ⟨hdet, fun f hf => he f ?_⟩
      intro x hx
      have h := hx S hS ht
      rw [heq] at h
      exact h.2 f hf
  · exact fun S hS _ => hS.one_mem
  · exact fun x hx y hy S hS ht => hS.mul_mem _ (hx S hS ht) _ (hy S hS ht)
  · intro g hg
    have hu := isUnit_iff_ne_zero.mpr (inv g hg)
    refine ⟨g⁻¹, ?_, g.mul_nonsing_inv hu, g.nonsing_inv_mul hu⟩
    intro S hS ht
    obtain ⟨v, hv, he, _⟩ := hS.inverse_mem g (hg S hS ht)
    have hv' : v = g⁻¹ := by
      calc
        v = g⁻¹ * (g * v) := by rw [← Matrix.mul_assoc, g.nonsing_inv_mul hu, Matrix.one_mul]
        _ = g⁻¹ := by rw [he, Matrix.mul_one]
    rwa [hv'] at hv

end ZilberPink.Coordinates
