import ZilberPink.LineApproxBoxes
import ZilberPink.LineApproxSize
import Mathlib.Algebra.Polynomial.OfFn

/-!
# A small linear form in the powers of a complex number
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

private def pack {n b : ℕ} (i : Fin n → Fin b) : Polynomial ℤ :=
  ofFn n (fun j => ((i j).val : ℤ))

private theorem pack_inj (n b : ℕ) : Function.Injective (pack (n:=n) (b:=b)) := by
  intro i j h
  have h' := injective_ofFn n h
  ext k
  exact_mod_cast congrFun h' k

private theorem pack_bound {n b : ℕ} (i : Fin n → Fin b) (k : ℕ) : ‖(poly (pack i)).coeff k‖ ≤ b := by
  simp only [poly,pack,coeff_map]
  rcases lt_or_ge k n with h|h
  · rw [ofFn_coeff_eq_val_of_lt _ h]
    simp
  · simp [ofFn_coeff_eq_zero_of_ge _ h]

private theorem eval_bound {t : ℂ} {n b c : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) (ht : ‖t‖ ≤ c)
    (i : Fin n → Fin b) : ‖(poly (pack i)).eval t‖ ≤ (n*b*c^n:ℕ) := by
  have hd : (poly (pack i)).natDegree < n := by rw [degree_poly]; exact ofFn_natDegree_lt hn _
  rw [eval_eq_sum_range' hd]
  calc
    _ ≤ ∑ k ∈ Finset.range n, ‖(poly (pack i)).coeff k * t^k‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.range n, (b:ℝ)*(c:ℝ)^n := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_mul,norm_pow]
      exact mul_le_mul (pack_bound i k) ((pow_le_pow_left₀ (norm_nonneg _) ht k).trans
        (pow_le_pow_right₀ (by exact_mod_cast hc) (Finset.mem_range.mp hk).le)) (by positivity) (by positivity)
    _ = _ := by simp [mul_assoc]

theorem small_polynomial {t : ℂ} {n b c R S : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) (ht : ‖t‖ ≤ c)
    (hr : n*b*c^n ≤ R) (h : (2*R*S+1)^2 < b^n) :
    ∃ f : Polynomial ℤ, f ≠ 0 ∧ f.natDegree < n ∧
      (∀ k, ‖(poly f).coeff k‖ ≤ 2*(b:ℝ)) ∧ ‖(poly f).eval t‖ * S < 2 := by
  classical
  let F := fun i : Fin n → Fin b => (poly (pack i)).eval t
  obtain ⟨i,j,hi,he⟩ := exists_close R S F (fun i => (eval_bound hn hc ht i).trans (by exact_mod_cast hr))
    (by simpa using h)
  refine ⟨pack i - pack j,sub_ne_zero.mpr ((pack_inj _ _).ne hi),?_,?_,?_⟩
  · refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_) <;> exact ofFn_natDegree_lt hn _
  · intro k
    rw [poly,Polynomial.map_sub,coeff_sub]
    exact (norm_sub_le _ _).trans (by linarith [pack_bound i k,pack_bound j k])
  · simpa only [poly,Polynomial.map_sub,eval_sub,F] using he

end
end ZilberPink.Precision.LineApprox
