import ZilberPink.RatioLogSignal

/-!
# Stability of the grid under perturbation of a frequency
-/

namespace ZilberPink.RatioLog

open Filter Set CauchyJet
open scoped Topology
noncomputable section

def b (k : ℕ) : ℝ := 2^k

theorem b_one (k : ℕ) : 1 ≤ b k := one_le_pow₀ (by norm_num)
theorem b_pos (k : ℕ) : 0 < b k := zero_lt_one.trans_le (b_one k)
theorem b_add (i j : ℕ) : b (i+j) = b i * b j := pow_add ..
theorem b_mul (i j : ℕ) : b (i*j) = b i ^j := pow_mul ..
theorem b_mono {i j : ℕ} (h : i ≤ j) : b i ≤ b j := pow_le_pow_right₀ (by norm_num) h

private theorem pow_gap {x y : ℂ} {B : ℝ} (hB : 1 ≤ B) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (r : ℕ) :
    ‖x^r-y^r‖ ≤ (2*B)^r * ‖x-y‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hk : ‖y^r‖ ≤ (2*B)^r := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) r
    calc
      _ = ‖(x^r-y^r)*x+y^r*(x-y)‖ := by rw [pow_succ,pow_succ]; congr 1; ring
      _ ≤ ‖x^r-y^r‖*‖x‖+‖y^r‖*‖x-y‖ := by simpa only [norm_mul] using norm_add_le ((x^r-y^r)*x) (y^r*(x-y))
      _ ≤ ((2*B)^r * ‖x-y‖)*B + (2*B)^r * ‖x-y‖ := by gcongr
      _ ≤ _ := by
        rw [pow_succ]
        linarith only [mul_le_mul_of_nonneg_left hB (show 0 ≤ (2*B)^r * ‖x-y‖ by positivity)]

variable {L m k H : ℕ} {α β γ : ℂ} {c : Grid L → ℤ}

theorem table_gap (hL : (L:ℝ) ≤ b m) (hc : ∀ i, ‖(c i:ℂ)‖ ≤ b H)
    (ha : ‖α‖ ≤ b k) (hb : ‖β‖ ≤ b m) (hg : ‖γ‖ ≤ b m) (s r : ℕ) :
    ‖table α β c s r - table α γ c s r‖ ≤
      b (3*m+H+(2*m+2)*r+k*(s*L)) * ‖β-γ‖ := by
  have hp := b_pos m
  have hH := b_pos H
  have hk := b_pos k
  have hfreq (δ : ℂ) (hδ : ‖δ‖ ≤ b m) (i : Grid L) : ‖freq δ i‖ ≤ b (2*m+1) := by
    refine (freq_bound δ i).trans ?_
    rw [two_mul,b_add,b_add,show b 1 = 2 by norm_num [b]]
    have h := mul_le_mul hL (show 1+‖δ‖ ≤ 2*b m by linarith only [hδ,b_one m]) (by positivity) hp.le
    linarith only [h]
  have hd (i : Grid L) : ‖freq β i - freq γ i‖ ≤ b m * ‖β-γ‖ := by
    rw [freq,freq,add_sub_add_left_eq_sub,← mul_sub,norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr i.2.isLt.le).trans hL) (norm_nonneg _)
  have hv (i : Grid L) : ‖freq β i ^ r - freq γ i ^ r‖ ≤ b ((2*m+2)*r) * (b m * ‖β-γ‖) := by
    refine (pow_gap (b_one _) (hfreq β hb i) (hfreq γ hg i) r).trans ?_
    rw [b_mul,show 2*m+2 = 1+(2*m+1) by omega,b_add 1,show b 1 = 2 by norm_num [b]]
    exact mul_le_mul_of_nonneg_left (hd i) (pow_nonneg (mul_nonneg (by norm_num) (b_pos _).le) _)
  let U := b H * (b ((2*m+2)*r)*(b m * ‖β-γ‖)*b (k*(s*L)))
  have hu (i : Grid L) : ‖(c i:ℂ)*cell α β s r i - (c i:ℂ)*cell α γ s r i‖ ≤ U := by
    rw [← mul_sub,cell,cell,← sub_mul,norm_mul,norm_mul,norm_pow]
    have hz : ‖α‖^(s*i.2.val) ≤ b (k*(s*L)) := by
      rw [b_mul]
      exact (pow_le_pow_left₀ (norm_nonneg _) ha _).trans (pow_le_pow_right₀ (b_one k) (Nat.mul_le_mul_left s i.2.isLt.le))
    exact mul_le_mul (hc i) (mul_le_mul (hv i) hz (by positivity)
      ((norm_nonneg _).trans (hv i))) (by positivity) hH.le
  have hg' := b_pos ((2*m+2)*r)
  have hk' := b_pos (k*(s*L))
  rw [table,table,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _i : Grid L, U := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hu i)
    _ = (L:ℝ)*L*U := by simp [Grid]
    _ ≤ (b m*b m)*U := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hL hL (by positivity) hp.le) (by unfold U; positivity)
    _ = _ := by unfold U; rw [show 3*m=m+m+m by omega]; simp only [b_add]; ring

end
end ZilberPink.RatioLog
