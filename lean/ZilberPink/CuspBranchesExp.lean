import ZilberPink.CuspBalanceGap

/-!
# Exponential separation under bounded additive errors
-/

namespace ZilberPink.Legendre.CuspBranches

open Filter CM Delta Set CuspBalance
open scoped Topology
noncomputable section

private theorem exp_diff {x y a : ℝ} (h : y ≤ x) (ha : 1 ≤ a) (hb : 1 ≤ a*(x-y)) :
    Real.exp x ≤ 2*a*(Real.exp x - Real.exp y) := by
  have h₀ : 0 ≤ Real.exp x - Real.exp y := sub_nonneg.mpr (Real.exp_le_exp.mpr h)
  have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x-y)) (Real.exp_pos y).le
  rw [Real.exp_sub,div_mul_cancel₀ _ (Real.exp_ne_zero y)] at ht
  have h₁ := mul_le_mul_of_nonneg_left ht (show 0 ≤ a by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hb (Real.exp_pos y).le
  have h₃ := mul_le_mul_of_nonneg_right ha h₀
  linarith only [h₁,h₂,h₃]

theorem exp_squares {x y K M : ℝ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ M) (hy' : y ≤ M) (hg : 1 ≤ K * |x^2 - y^2|) :
    max (Real.exp (Real.pi*x)) (Real.exp (Real.pi*y)) ≤
      4*K*M*|Real.exp (Real.pi*x)-Real.exp (Real.pi*y)| := by
  wlog h : y ≤ x generalizing x y
  · rw [max_comm,abs_sub_comm]
    exact this hy hx hy' hx' (by rwa [abs_sub_comm]) (le_of_not_ge h)
  have h' := mul_le_mul_of_nonneg_left h Real.pi_pos.le
  have he := Real.exp_le_exp.mpr h'
  rw [max_eq_left he,abs_of_nonneg (sub_nonneg.mpr he)]
  have ht : 1 ≤ (2*K*M)*(Real.pi*x-Real.pi*y) := by
    rw [abs_of_nonneg (by nlinarith : 0 ≤ x^2-y^2)] at hg
    calc
      _ ≤ K*(x^2-y^2) := hg
      _ = K*(x+y)*(x-y) := by ring
      _ ≤ K*(2*M)*(Real.pi*(x-y)) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        · exact le_mul_of_one_le_left (by linarith) (by linarith [Real.two_le_pi])
        · linarith
        positivity
      _ = _ := by ring
  linarith only [exp_diff h' (show 1 ≤ 2*K*M by nlinarith) ht]

def loss (C : ℝ) (d : ℕ) := C*d*2^(d-1)

private theorem estimate {x X t D : ℝ} {d e : ℕ} (he : 0 < e) (hD : 0 ≤ D)
    (ht : 1 ≤ t) (hDt : D ≤ t) (hx : 0 ≤ x) (hX : 0 ≤ X) (hh : |x-X| ≤ D) (hl : X ≤ t^e) :
    |x^d-X^d| ≤ loss D d * t^(d*e-1) := by
  have h : D ≤ t^e := hDt.trans (by simpa only [pow_one] using pow_le_pow_right₀ ht (show 1 ≤ e from he))
  have hu : x ≤ 2*t^e := by linarith [(abs_le.mp hh).2]
  have hv : X ≤ 2*t^e := by linarith
  rw [abs_le,Nat.mul_comm d e]
  constructor
  · have hk := power_error (d:=d) he ht hX hx hv hu hD (by linarith [(abs_le.mp hh).1])
    unfold loss
    linarith only [hk]
  exact power_error he ht hx hX hu hv hD (by linarith [(abs_le.mp hh).2])

private theorem absorb_gap {x y X Y H K : ℝ} (hK : 1 ≤ K) (hH : 0 ≤ H)
    (hx : |x-X| ≤ H) (hy : |y-Y| ≤ H)
    (hg : max X Y ≤ K*|X-Y|) (hr : 4*K*H ≤ max X Y) :
    max x y ≤ 4*K*|x-y| := by
  have ht : |X-Y| ≤ |x-y|+2*H := by
    apply abs_le.mpr
    obtain ⟨_,_⟩ := abs_le.mp hx
    obtain ⟨_,_⟩ := abs_le.mp hy
    constructor <;> linarith [neg_le_abs (x-y),le_abs_self (x-y)]
  have hl := mul_le_mul_of_nonneg_left ht (show 0 ≤ K by linarith)
  have hm := mul_le_mul_of_nonneg_right hK hH
  apply max_le <;> linarith only [hl,hm,hH,hg,hr,(abs_le.mp hx).2,(abs_le.mp hy).2,le_max_left X Y,le_max_right X Y]

theorem power_gap {x y X Y t D K : ℝ} {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (ht : 1 ≤ t) (hD : 0 ≤ D) (hDt : D ≤ t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hu : |x-X| ≤ D) (hv : |y-Y| ≤ D)
    (hm : max (X^d) (Y^e) = t^(d*e)) (hK : 1 ≤ K) (hg : max (X^d) (Y^e) ≤ K*|X^d-Y^e|)
    (ha : 4*K*(loss D d + loss D e) ≤ t) :
    max (x^d) (y^e) ≤ 4*K*|x^d-y^e| := by
  have hX' : X ≤ t^e := by
    by_contra! h
    have hp := pow_lt_pow_left₀ h (show 0 ≤ t^e by positivity) hd.ne'
    rw [← pow_mul,Nat.mul_comm e d,← hm] at hp
    exact hp.not_ge (le_max_left _ _)
  have hY' : Y ≤ t^d := by
    by_contra! h
    have hp := pow_lt_pow_left₀ h (show 0 ≤ t^d by positivity) he.ne'
    rw [← pow_mul,← hm] at hp
    exact hp.not_ge (le_max_right _ _)
  have hl (k : ℕ) : 0 ≤ loss D k := by unfold loss; positivity
  let H := (loss D d + loss D e)*t^(d*e-1)
  have he' := estimate (d:=d) he hD ht hDt hx hX hu hX'
  have hd' := estimate (d:=e) hd hD ht hDt hy hY hv hY'
  rw [Nat.mul_comm e d] at hd'
  have hhh : 0 ≤ H := mul_nonneg (add_nonneg (hl d) (hl e)) (by positivity)
  refine absorb_gap hK hhh (he'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hl e)) (by positivity)))
    (hd'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hl d)) (by positivity))) hg ?_
  unfold H
  rw [hm,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans_eq ?_
  rw [← pow_succ',Nat.sub_add_cancel (mul_pos hd he)]

end
end ZilberPink.Legendre.CuspBranches
