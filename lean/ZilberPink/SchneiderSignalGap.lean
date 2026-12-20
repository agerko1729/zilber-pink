import ZilberPink.SchneiderDiskGap
import ZilberPink.SchneiderSignal

/-! Perturbation estimate for integer grid polynomials in two elliptic functions. -/

namespace ZilberPink.Schneider

open RatioLog CauchyJet
noncomputable section

variable {m H L : ℕ}

theorem grid_sum (hL : L*L ≤ 2^m) {v : Grid L → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, ‖v i‖ ≤ B) : ‖∑ i, v i‖ ≤ b m*B := by
  have he : (L:ℝ)*L ≤ b m := by unfold b;exact_mod_cast hL
  calc
    _ ≤ ∑ _i : Grid L, B := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h i)
    _ = (L:ℝ)*L*B := by simp [Grid]
    _ ≤ _ := mul_le_mul_of_nonneg_right he hB

theorem power_gap {x y : ℂ} {B : ℝ} (hB : 1 ≤ B) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (k : ℕ) :
    ‖x^k-y^k‖ ≤ (2*B)^k*‖x-y‖ := by
  induction k with
  | zero => simp
  | succ k h =>
    have he : ‖y^k‖ ≤ (2*B)^k * B := by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (show ‖y‖ ≤ 2*B by linarith) k).trans
        (le_mul_of_one_le_right (by positivity) hB)
    rw [show x^(k+1)-y^(k+1) = x*(x^k-y^k)+y^k*(x-y) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    calc
      _ ≤ B*((2*B)^k*‖x-y‖)+((2*B)^k*B)*‖x-y‖ := by gcongr
      _ = _ := by rw [pow_succ];ring

namespace Curve

theorem signal_gap (D : Curve) {u β : ℂ} {ρ B : ℝ} {c : Grid L → ℤ}
    (hB : 1 ≤ B) (hb : 2*B ≤ b m) (hL : L*L ≤ 2^m) (hc : ∀ i, ‖(c i:ℂ)‖ ≤ b H)
    (h₁ : DiskBound (D.line u 1) ρ B) (h₂ : DiskBound (D.line u β) ρ B)
    (h₃ : DiskBound (D.line u D.tau) ρ B)
    (hd : ∀ z, ‖z‖ ≤ ρ → ‖D.line u β z - D.line u D.tau z‖ ≤ B*‖β-D.tau‖) :
    DiskBound (fun z => D.signal u c D.tau z - D.signal u c β z) ρ
      (b (H+2*m*(L+1))*‖β-D.tau‖) := by
  have hp : B ≤ b m := by linarith
  have ha (δ : ℂ) (hδ : DiskBound (D.line u δ) ρ B) (z) (hz : ‖z‖ ≤ ρ) :
      AnalyticAt ℂ (D.signal u c δ) z :=
    Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul
      (((h₁.analytic z hz).pow i.1.val).mul ((hδ.analytic z hz).pow i.2.val))
  refine ⟨h₁.pos,fun z hz => (ha _ h₃ z hz).sub (ha _ h₂ z hz),fun z hz => ?_⟩
  have hk {U : ℝ} (hU : 0 ≤ U) (he : U ≤ b m) (j : Fin L) : U^j.val ≤ b (m*L) := by
    rw [b_mul]
    exact (pow_le_pow_left₀ hU he _).trans (pow_le_pow_right₀ (b_one _) j.isLt.le)
  have hw (j : Fin L) : ‖D.line u D.tau z ^ j.val - D.line u β z ^ j.val‖ ≤
      b (m*L) * (b m * ‖β-D.tau‖) := by
    rw [norm_sub_rev]
    exact (power_gap hB (h₂.bound z hz) (h₃.bound z hz) _).trans
      (mul_le_mul (hk (by positivity) hb j)
        ((hd z hz).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))) (norm_nonneg _) (b_pos _).le)
  have hM := b_pos (m*L)
  have hH := b_pos H
  have hm := b_pos m
  rw [signal,signal,← Finset.sum_sub_distrib,
    show b (H+2*m*(L+1))*‖β-D.tau‖ = b m * (b H * (b (m*L) * (b (m*L) * (b m * ‖β-D.tau‖)))) by
      rw [show H+2*m*(L+1) = m+H+m*L+m*L+m by ring];simp only [b_add,mul_assoc]]
  apply grid_sum hL (by positivity)
  intro i
  rw [← mul_sub,← mul_sub,norm_mul,norm_mul,norm_pow]
  exact mul_le_mul (hc i) (mul_le_mul (hk (norm_nonneg _) ((h₁.bound z hz).trans hp) i.1)
    (hw i.2) (norm_nonneg _) hM.le) (by positivity) hH.le

end Curve
end
end ZilberPink.Schneider
