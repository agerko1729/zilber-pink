import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace ZilberPink.Thermal

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix
variable {I J : Type} [Fintype I] [Fintype J]

def power (A : Matrix I J ℂ) (p : ℕ) : Matrix (Fin p → I) (Fin p → J) ℂ :=
  fun i j => ∏ k, A (i k) (j k)

def frobenius (A : Matrix I J ℂ) : ℝ := Real.sqrt (∑ i, ∑ j, ‖A i j‖^2)

theorem row_bound (A : Matrix I J ℂ) {b : ℝ}
    (h : ∀ v, ∑ i, ‖A.mulVec v i‖^2 ≤ b^2 * ∑ j, ‖v j‖^2) (i : I) :
    ∑ j, ‖A i j‖^2 ≤ b^2 := by
  let v := fun j => star (A i j)
  let s := ∑ j, ‖A i j‖^2
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : A.mulVec v i = (s:ℂ) := by
    unfold mulVec dotProduct v s
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ => (Complex.mul_conj _).trans (congrArg Complex.ofReal (Complex.sq_norm _).symm)
  have hh := (Finset.single_le_sum (f := fun i => ‖A.mulVec v i‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (h v)
  rw [he,Complex.norm_real,Real.norm_of_nonneg hs] at hh
  simp only [v,norm_star] at hh
  change s^2 ≤ b^2 * s at hh
  change s ≤ b^2
  by_contra! hn
  have hpos := (sq_nonneg b).trans_lt hn
  exact (not_le_of_gt (by simpa only [pow_two] using mul_lt_mul_of_pos_right hn hpos)) hh

/-- Includes projections onto any subset of columns or tensor entries. -/
theorem frobenius_power (A : Matrix I J ℂ) {b : ℝ}
    (h : ∀ v, ∑ i, ‖A.mulVec v i‖^2 ≤ b^2 * ∑ j, ‖v j‖^2)
    {p : ℕ} {C : Matrix (Fin p → I) (Fin p → J) ℂ} (hC : ∀ i j, ‖C i j‖ ≤ ‖power A p i j‖) :
    (frobenius C)^2 ≤ ((Fintype.card I:ℝ)*b^2)^p := by
  classical
  have hs (i : Fin p → I) : (∑ j : Fin p → J, ‖C i j‖^2) ≤ (b^2)^p := by
    calc
      _ ≤ ∑ j : Fin p → J, ∏ k : Fin p, ‖A (i k) (j k)‖^2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Finset.prod_pow,← norm_prod]
        exact pow_le_pow_left₀ (norm_nonneg _) (hC i j) _
      _ = ∏ k : Fin p, ∑ j : J, ‖A (i k) j‖^2 := by rw [Fintype.prod_sum]
      _ ≤ ∏ _ : Fin p, b^2 := Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (fun k _ => row_bound A h (i k))
      _ = _ := by simp
  rw [frobenius,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))]
  calc
    _ ≤ ∑ _ : Fin p → I, (b^2)^p := Finset.sum_le_sum fun i _ => hs i
    _ = _ := by simp [mul_pow]

theorem log_frobenius_power [Nonempty I] (A : Matrix I J ℂ) {b : ℝ}
    (h : ∀ v, ∑ i, ‖A.mulVec v i‖^2 ≤ (Real.exp b)^2 * ∑ j, ‖v j‖^2)
    {p : ℕ} {C : Matrix (Fin p → I) (Fin p → J) ℂ} (hC : ∀ i j, ‖C i j‖ ≤ ‖power A p i j‖)
    (hn : C ≠ 0) : Real.log (frobenius C) ≤ p*(Real.log (Fintype.card I)/2+b) := by
  classical
  have he : ∃ i j, C i j ≠ 0 := by
    by_contra! hh
    exact hn (Matrix.ext hh)
  obtain ⟨i,j,hij⟩ := he
  have hp : 0 < frobenius C := by
    unfold frobenius
    apply Real.sqrt_pos.mpr
    refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) ⟨i,Finset.mem_univ _,?_⟩
    exact Finset.sum_pos' (by intros; positivity) ⟨j,Finset.mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr hij)⟩
  have hl := Real.log_le_log (sq_pos_of_pos hp) (frobenius_power A h hC)
  rw [Real.log_pow,Real.log_pow,Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') (by positivity),Real.log_pow,Real.log_exp] at hl
  norm_num only [Nat.cast_ofNat] at hl
  linarith

end
end ZilberPink.Thermal
