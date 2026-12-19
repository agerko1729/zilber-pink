import ZilberPink.ParameterNormalized
import ZilberPink.ParameterMarked

/-!
# Marked fiber tests from projective heights
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Polynomial
namespace Equation

structure HeightData (P : Finset ℂ) (d : ℕ) (H : ℝ) (p : Poly) : Prop where
  nonzero : p ≠ 0
  degree : p.natDegree ≤ d
  coeff_degree : ∀ i, (p.coeff i).natDegree ≤ d
  removed : ∀ z ∈ p.leadingCoeff.roots, z ∈ P
  height : Projective d H p

variable {d : ℕ} {H : ℝ} {p : Poly} {P : Finset ℂ}

theorem HeightData.bounded (h : HeightData P d H p) (hH : 0 ≤ H) :
    Bounded P d H (normalized p) := by
  refine ⟨(normalized_degree h.nonzero).le.trans h.degree,?_,?_,?_,?_⟩
  · intro i
    rw [normalized,coeff_C_mul]
    exact (natDegree_C_mul_le _ _).trans (h.coeff_degree i)
  · intro i j
    rw [coeff_normalized]
    by_cases hi : i ≤ d
    swap
    · rw [coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (lt_of_not_ge hi))]
      simp only [coeff_zero,zero_div,norm_zero]
      exact (Real.exp_pos _).le
    by_cases hj : j ≤ d
    swap
    · rw [coeff_eq_zero_of_natDegree_lt ((h.coeff_degree i).trans_lt (lt_of_not_ge hj)),zero_div,norm_zero]
      exact (Real.exp_pos _).le
    exact h.height.ratio (⟨i,Nat.lt_succ_of_le hi⟩,⟨j,Nat.lt_succ_of_le hj⟩)
      (⟨p.natDegree,Nat.lt_succ_of_le h.degree⟩,⟨p.leadingCoeff.natDegree,Nat.lt_succ_of_le (h.coeff_degree _)⟩)
  · rw [normalized_scalar h.nonzero,norm_one]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hH)
  rw [normalized_roots h.nonzero]
  exact h.removed

def HasHeight (P : Finset ℂ) (d : ℕ) (H : ℝ) (z y : ℂ) : Prop :=
  ∃ p : Poly, HeightData P d H p ∧ eval₂ (evalRingHom z) y p = 0

theorem HasHeight.bounded {z y : ℂ} (h : HasHeight P d H z y) (hH : 0 ≤ H) :
    HasBounded P d H z y := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨normalized p,hp.bounded hH,normalized_eval he⟩

def DataAt (P : Finset ℂ) (d : ℕ) (H : ℝ) (z : ℂ) (S : Finset ℂ) : Prop :=
  (∀ y ∈ S, HasHeight P d H z y) ∧ (∀ y ∈ S, ∀ v ∈ S, y ≠ v → HasHeight P d H z (y-v)⁻¹)

theorem DataAt.marked {z : ℂ} {X : Plane} (h : DataAt P d H z (insert X.w.val X.P)) (hH : 0 ≤ H) :
    Marked P d H z X :=
  ⟨fun y hy => (h.1 y hy).bounded hH,fun y hy v hv he => (h.2 y hy v hv he).bounded hH⟩

end Equation

end
end ZilberPink.Energy.Characters
