import ZilberPink.PacketCurveRelation
import Mathlib.Algebra.Polynomial.OfFn

/-!
# A finite list of rational linear tests for a bounded fiber

The list is chosen before seeing the individual
fiber. At least one test distinguishes a given
point from all other candidate values.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve

open Separation Coordinates Polynomial
noncomputable section
open scoped NumberField
open CycloSpecialization (atValue)

variable {n : ℕ}

def test (x : Vec n) (b : ℕ) : ℂ := ∑ i : Fin n, x i * (b:ℂ)^(i:ℕ)

theorem test_aut (x : Vec n) (b : ℕ) (τ : ℂ ≃+* ℂ) : τ (test x b) = test (τ ∘ x) b := by
  simp [test]

private theorem test_eval (x : Vec n) (b : ℕ) : (ofFn n x).eval (b:ℂ) = test x b := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp [test]
  rw [eval_eq_sum_range' (ofFn_natDegree_lt (by omega) x),← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [ofFn_coeff_eq_val_of_lt _ i.isLt]

theorem exists_test (S : Finset (Vec n)) (x : Vec n) :
    ∃ b ≤ S.card*n, ∀ y ∈ S, test y b = test x b → y = x := by
  classical
  let f := fun y => ofFn n y - ofFn n x
  let q := ∏ y ∈ S.erase x, f y
  have hh (y : Vec n) (hy : y ≠ x) : f y ≠ 0 := by
    intro h
    apply hy
    funext i
    have he := congrArg (fun f : Polynomial ℂ => f.coeff i.val) (sub_eq_zero.mp h)
    simpa only [ofFn_coeff_eq_val_of_lt _ i.isLt] using he
  have h₀ : q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun y hy => hh y (Finset.mem_erase.mp hy).1)
  have hdeg : q.natDegree ≤ S.card*n := calc
    _ ≤ ∑ y ∈ S.erase x, (f y).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _ ∈ S.erase x, n := by
      refine Finset.sum_le_sum fun y _ => (natDegree_sub_le _ _).trans ?_
      rcases eq_or_ne n 0 with rfl|hn
      · simp
      exact max_le (ofFn_natDegree_lt (by omega) y).le (ofFn_natDegree_lt (by omega) x).le
    _ ≤ _ := by simpa using Nat.mul_le_mul_right n (Finset.card_erase_le (s:=S) (a:=x))
  obtain ⟨b,hb⟩ : ∃ b : Fin (S.card*n+1), q.eval (b.val:ℂ) ≠ 0 := by
    by_contra! h
    exact h₀ (eq_zero_of_natDegree_lt_card_of_eval_eq_zero q (Nat.cast_injective.comp Fin.val_injective)
      h (by simpa using Nat.lt_succ_of_le hdeg))
  refine ⟨b,Nat.le_of_lt_succ b.isLt,fun y hy he => ?_⟩
  by_contra hn
  apply hb
  unfold q
  rw [eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hn,hy⟩)
  unfold f
  rw [eval_sub,test_eval,test_eval,he,sub_self]

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve
