import ZilberPink.TowerGrowthControl
import ZilberPink.StringGrowthLog

/-! # The successive height ratio of a logarithmic string -/

namespace ZilberPink.Coordinates.JointCusp.Pencils

open Matrix NormedSpace WeightEstimate DiskMetric Tower

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec k × Vec d → Mat r} {N : Fin k → Mat r} {I : Tower.Index k} {v : Vec r} {l n : ℕ}
    {T : List (Tower.Index k)} {m : Tower.Index k → ℤ} {R : ℝ}
    (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N)

include hn

theorem tower_string (hi : I ⊆ first T) (hl : n ≤ l) (hg : (l:ℤ)-2*n ≤ m I)
    (hr : star v = v) (hk : ((face N I)^(l+1)).mulVec v = 0)
    (hv : ∀ i ≤ l, ((face N I)^i).mulVec v ∈ h.growth T (fun J => m J+(2*n-2*i)) (R+1)) :
    ((face N I)^n).mulVec v ∈ h.growth (I::T) m R := by
  have hN : IsNilpotent (face N I) := nilpotent_generator hn.commute hn.nilp _
  have hN' : (face N I).map (starRingEnd ℂ) = face N I := hn.rational_ray _ (starRingAut (R := ℂ))
  obtain ⟨A,hA,ha⟩ := log_transfer hN hN' hr hk hl 1 le_rfl
  obtain ⟨b,C,hb,hC,hc⟩ := h.control_finite T (R+1) (fun i : Fin (l+1) => ((face N I)^i.val).mulVec v)
    (fun i J => m J+(2*n-2*i.val)) (fun i => hv _ (Nat.le_of_lt_succ i.isLt))
  refine ⟨b,A*C,hb,by positivity,fun y hy z hz u hu => ?_⟩
  have hb' := zero_lt_one.trans hb
  have hs := hb.trans_le (first_ge hy.2)
  let s := y (first T)
  let t := y I
  have hs' : 0 < s := zero_lt_one.trans hs
  have ht : s ≤ t := hy.1
  obtain ⟨q,hq,hz',hq'⟩ := hz.lower hi hy hb'
  have hf := h.face_shift hn I q hq (mem_ball_zero_iff.mpr (hu.trans_lt (by norm_num : (1/2:ℝ) < 1)))
  let S := factor y m T
  have hS : 0 < S := factor_pos m hy.2 hb'
  let L := C*S*s^(2*(n:ℤ)-l)
  have hx (x : ℂ) (hx : x.im = s) (hx' : |x.re| ≤ 1) (i : ℕ) (hi : i ≤ l) :
      sq w a Q (H (rayAt I q x,u)) (((face N I)^i).mulVec v) ≤ L*s^((l:ℤ)-2*i) := by
    have hb := hc ⟨i,by omega⟩ y hy.2 _ (hq' _ hx hx') u hu
    rw [factor_add _ _ hy.2 hb'] at hb
    refine hb.trans_eq ?_
    change C*(S*s^(2*(n:ℤ)-2*i)) = _
    unfold L
    rw [mul_assoc (C*S),← zpow_add₀ hs'.ne',show 2*(n:ℤ)-l+((l:ℤ)-2*i) = 2*n-2*i by omega,mul_assoc]
  have he := ha hf hs (show 0 ≤ L by unfold L;positivity) hx ((t:ℂ)*Complex.I) (by simpa using ht) (by simp)
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero] at he
  rw [hz'] at he
  have h₁ : 1 ≤ t/s := (one_le_div hs').mpr ht
  calc
    _ ≤ A*L*t^((l:ℤ)-2*n) := he
    _ = (A*C)*((t/s)^((l:ℤ)-2*n)*S) := by
      unfold L
      rw [show 2*(n:ℤ)-l = -((l:ℤ)-2*n) by omega,_root_.zpow_neg,div_zpow]
      ring
    _ ≤ (A*C)*((t/s)^(m I)*S) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ h₁ hg) hS.le) (by positivity)

end ZilberPink.Coordinates.JointCusp.Pencils
