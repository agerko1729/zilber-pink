import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Testing a logarithmic norm on eigenvectors

Averaging the logarithm of a norm may destroy the
triangle inequality. Homogeneity on lines is enough
to control the trace, even for nonsemisimple matrices.
-/

namespace ZilberPink.Energy.Hermitian

open Matrix

abbrev Vec (r : ℕ) := Fin r → ℂ
abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℂ

variable {r : ℕ}

def LogHomogeneous (f : Vec r → ℝ) : Prop :=
  ∀ (a : ℂ), a ≠ 0 → ∀ v, v ≠ 0 → f (a • v) = Real.log ‖a‖ + f v

def Growth (f : Vec r → ℝ) (A : Mat r) (D : ℝ) : Prop :=
  ∀ v, A.mulVec v ≠ 0 → f (A.mulVec v) ≤ f v + D

private theorem sum_bound (s : Multiset ℂ) (d : ℝ) (h : ∀ a ∈ s, ‖a‖ ≤ d) :
    ‖s.sum‖ ≤ s.card * d := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm ((s.card : ℝ) * d)]
    exact (norm_add_le _ _).trans (add_le_add (h a (Multiset.mem_cons_self _ _))
      (ih fun b hb => h b (Multiset.mem_cons_of_mem hb)))

theorem Growth.trace {f : Vec r → ℝ} {A : Mat r} {D : ℝ}
    (h : Growth f A D) (hf : LogHomogeneous f) :
    ‖A.trace‖ ≤ r * Real.exp D := by
  have hb (a : ℂ) (ha : a ∈ A.charpoly.roots) : ‖a‖ ≤ Real.exp D := by
    by_cases hn : a = 0
    · rw [hn, norm_zero]
      exact (Real.exp_pos _).le
    have he : Module.End.HasEigenvalue A.mulVecLin a := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin]
      exact Polynomial.isRoot_of_mem_roots ha
    obtain ⟨v, hv⟩ := he.exists_hasEigenvector
    have heq : A.mulVec v = a • v := hv.apply_eq_smul
    have hg := h v (by rw [heq]; exact smul_ne_zero hn hv.2)
    rw [heq, hf a hn v hv.2, add_comm (f v)] at hg
    rw [← Real.exp_log (norm_pos_iff.mpr hn)]
    exact Real.exp_le_exp.mpr (le_of_add_le_add_right hg)
  rw [trace_eq_sum_roots_charpoly]
  simpa only [← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots, charpoly_natDegree_eq_dim,
    Fintype.card_fin] using sum_bound _ _ hb

end ZilberPink.Energy.Hermitian
