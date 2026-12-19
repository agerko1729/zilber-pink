import ZilberPink.LineApproxSize
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Bounds for evaluation and differentiation in one variable

The common majorant controls the number of terms
and the geometric growth of the powers on a disk.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

open Metric

variable {p q : Polynomial ℂ} {A : ℝ} {m i j : ℕ} {t : ℂ}

def Bounds (A : ℝ) (i : ℕ) (p : Polynomial ℂ) := ∀ k, ‖p.coeff k‖ ≤ A^i

structure Majorant (m : ℕ) (t : ℂ) (A : ℝ) : Prop where
  large : 8 ≤ A
  degree : (m:ℝ)+1 ≤ A
  disk : (1+‖t‖)^m ≤ A
  away : 1 ≤ A * ‖t‖

variable (h : Majorant m t A)
include h

theorem Majorant.one : 1 ≤ A := by linarith [h.large]

theorem Majorant.pos : 0 < A := zero_lt_one.trans_le h.one

theorem Bounds.mono (hp : Bounds A i p) (hi : i ≤ j) : Bounds A j p :=
  fun k => (hp k).trans (pow_le_pow_right₀ h.one hi)

theorem Bounds.add (hp : Bounds A i p) (hq : Bounds A i q) : Bounds A (i+1) (p+q) := by
  intro k
  rw [coeff_add,pow_succ]
  refine (norm_add_le _ _).trans ?_
  linarith [hp k,hq k,mul_le_mul_of_nonneg_left (show 2 ≤ A by linarith [h.large]) (pow_nonneg h.pos.le i)]

theorem Bounds.mul (hp : Bounds A i p) (hq : Bounds A j q) (hd : (p*q).natDegree ≤ m) :
    Bounds A (i+j+1) (p*q) := by
  intro k
  rcases le_or_gt k m with hk|hk
  swap
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hk),norm_zero]
    exact pow_nonneg h.pos.le _
  have hk' : (k:ℝ)+1 ≤ A := (add_le_add_left (Nat.cast_le.mpr hk) 1).trans h.degree
  rw [coeff_mul]
  calc
    _ ≤ ∑ ab ∈ Finset.antidiagonal k, ‖p.coeff ab.1 * q.coeff ab.2‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.antidiagonal k, A^(i+j) := by
      refine Finset.sum_le_sum fun ab _ => ?_
      rw [norm_mul,pow_add]
      exact mul_le_mul (hp _) (hq _) (norm_nonneg _) (pow_nonneg h.pos.le _)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.Nat.card_antidiagonal,Nat.cast_add,Nat.cast_one,pow_succ']
      exact mul_le_mul_of_nonneg_right hk' (pow_nonneg h.pos.le _)

theorem Bounds.derivative (hp : Bounds A i p) (hd : p.natDegree ≤ m) : Bounds A (i+1) p.derivative := by
  intro k
  rw [coeff_derivative,norm_mul,pow_succ]
  rcases lt_or_ge k m with hk|hk
  · have he : ‖(k:ℂ)+1‖ ≤ A := by
      rw [← Nat.cast_add_one,Complex.norm_natCast]
      exact (Nat.cast_le.mpr hk).trans (by linarith [h.degree])
    exact mul_le_mul (hp _) he (norm_nonneg _) (pow_nonneg h.pos.le _)
  rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (Nat.lt_succ_of_le hk)),norm_zero,zero_mul]
  exact mul_nonneg (pow_nonneg h.pos.le _) h.pos.le

theorem Bounds.eval (hp : Bounds A i p) (hd : p.natDegree ≤ m) {x : ℂ} (hx : ‖x‖ ≤ 1+‖t‖) :
    ‖p.eval x‖ ≤ A^(i+2) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  calc
    _ ≤ ∑ k ∈ Finset.range (m+1), ‖p.coeff k * x^k‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.range (m+1), A^(i+1) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hb := pow_le_pow_right₀ (show 1 ≤ 1+‖t‖ by linarith [norm_nonneg t])
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      rw [norm_mul,norm_pow,pow_succ]
      exact mul_le_mul (hp k) ((pow_le_pow_left₀ (norm_nonneg _) hx _).trans (hb.trans h.disk))
        (by positivity) (pow_nonneg h.pos.le _)
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,show i+2 = (i+1)+1 by omega,
        pow_succ' A (i+1)]
      exact mul_le_mul_of_nonneg_right h.degree (pow_nonneg h.pos.le _)

omit h in
theorem derivative_degree (hd : p.natDegree ≤ m) : p.derivative.natDegree ≤ m :=
  (natDegree_derivative_le p).trans ((Nat.sub_le _ _).trans hd)

theorem Bounds.second (hp : Bounds A i p) (hd : p.natDegree ≤ m) : ‖p.derivative.derivative.eval t‖ ≤ A^(i+4) :=
  ((hp.derivative h hd).derivative h (derivative_degree hd)).eval h (derivative_degree (derivative_degree hd)) (by linarith)

theorem Bounds.near_root (hp : Bounds A i p) (hd : p.natDegree ≤ m) {z : ℂ} (hz : p.eval z = 0) (ht : ‖t-z‖ ≤ 1) :
    ‖p.eval t‖ ≤ A^(i+3) * ‖t-z‖ := by
  let B := closedBall (0:ℂ) (1+‖t‖)
  have ht' : t ∈ B := mem_closedBall_zero_iff.mpr (by linarith)
  have hz' : z ∈ B := mem_closedBall_zero_iff.mpr (by linarith [norm_sub_norm_le z t,norm_sub_rev z t])
  have he (x : ℂ) (hx : x ∈ B) : ‖deriv (fun y => p.eval y) x‖ ≤ A^(i+3) := by
    rw [(p.hasDerivAt x).deriv]
    exact (hp.derivative h hd).eval h (derivative_degree hd) (mem_closedBall_zero_iff.mp hx)
  have hl := (convex_closedBall (0:ℂ) (1+‖t‖)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (p.hasDerivAt x).differentiableAt) he hz' ht'
  simpa only [hz,sub_zero] using hl

end
end ZilberPink.Precision.LineApprox
