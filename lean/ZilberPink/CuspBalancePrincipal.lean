import ZilberPink.CuspBalanceGap

/-!
# Simultaneous principal values from an equation at infinity

A weighted power comparison after conjugating the larger weighted
discriminant to its principal form forces both periods to be principal
and the two weighted discriminants to coincide.
-/

namespace ZilberPink.Legendre.CuspBalance

open Filter CM Delta Set
open scoped Topology
noncomputable section

def Balanced (d e : ℕ) (F : ℂ → ℂ → Prop) : Prop :=
  ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → ∀ x y, ‖x‖ ≤ 2*t^e → ‖y‖ ≤ 2*t^d →
    F x y → |‖x‖^d - ‖y‖^e| ≤ C*t^(d*e-1)

variable {d e : ℕ} {F : ℂ → ℂ → Prop}

theorem Balanced.swap (h : Balanced d e F) : Balanced e d (fun y x => F x y) := by
  obtain ⟨C,h⟩ := h
  refine ⟨C,fun t ht y x hy hx he => ?_⟩
  rw [abs_sub_comm,Nat.mul_comm e d]
  exact h t ht x y hx hy he

private theorem force_large {x y : ℂ} {t D v C : ℝ} (hd : 0 < d) (he : 0 < e)
    (ht : 1 ≤ t) (hD : 0 ≤ D) (hDt : D ≤ t) (hv : 0 ≤ v)
    (hx : |‖x‖-t^e| ≤ D) (hy : ‖y‖ ≤ v+D)
    (hr : ‖x‖ ≤ 2*t^e → ‖y‖ ≤ 2*t^d → |‖x‖^d-‖y‖^e| ≤ C*t^(d*e-1))
    {M : ℝ} (hM : 0 ≤ M) (hgap : t^(d*e) ≤ M*(t^(d*e)-v^e)) :
    t ≤ M * (D*d*2^(d-1) + C + D*e*2^(e-1)) := by
  have hv' : v ≤ t^d := by
    by_contra! hh
    have h' := pow_le_pow_left₀ (by positivity : 0 ≤ t^d) hh.le e
    rw [← pow_mul] at h'
    exact (by positivity : 0 < t^(d*e)).not_ge
      (hgap.trans (mul_nonpos_of_nonneg_of_nonpos hM (sub_nonpos.mpr h')))
  have hp (k : ℕ) (hk : 0 < k) : D ≤ t^k :=
    hDt.trans (by simpa only [pow_one] using pow_le_pow_right₀ ht (show 1 ≤ k from hk))
  have hx' : ‖x‖ ≤ 2*t^e := by linarith [(abs_le.mp hx).2,hp e he]
  have hy' : ‖y‖ ≤ 2*t^d := by linarith [hp d hd]
  have h₁ := power_error (d:=d) he ht (show 0 ≤ t^e by positivity) (norm_nonneg x)
    (by linarith [hp e he]) hx' hD (by linarith [(abs_le.mp hx).1])
  rw [← pow_mul,Nat.mul_comm e d] at h₁
  have h₂ := (abs_le.mp (hr hx' hy')).2
  have h₃ := power_error (d:=e) hd ht (norm_nonneg y) hv hy' (by linarith [hp d hd]) hD hy
  have ha : t^(d*e) - v^e ≤ (D*d*2^(d-1)+C+D*e*2^(e-1))*t^(d*e-1) := by
    linarith only [h₁,h₂,h₃]
  apply le_of_mul_le_mul_right _ (show 0 < t^(d*e-1) by positivity)
  rw [← pow_succ',Nat.sub_add_cancel (mul_pos hd he),mul_assoc]
  exact hgap.trans (mul_le_mul_of_nonneg_left ha hM)

open UpperHalfPlane ModularGroup

theorem Balanced.principal (h : Balanced d e F) (hd : 0 < d) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ m, e^2*m ≤ d^2*n → ∀ z ∈ Points m, F (modulus n) (J z+768) →
      e^2*m = d^2*n ∧ J z = J (CM.principal m) := by
  obtain ⟨C,h⟩ := h
  obtain ⟨D,hD,hfd,hpr⟩ := estimate_domain 768
  let B := D*d*2^(d-1)+C+D*e*2^(e-1)
  filter_upwards [hpr,scale_large he (3*(d:ℝ)^2*B),scale_large he D,eventually_ge_atTop 2]
    with n hn hB hD' hn' m hm z hz hF
  by_contra hnz
  let w : ℍ := ⟨z,points_upper hz⟩
  obtain ⟨g,hg⟩ := exists_smul_mem_fd w
  let u := g • w
  have hj : J u = J z := modular_J.action g w
  have hu : (u:ℂ) ∈ Points m := by rw [show (u:ℂ) = frac g z from (frac_smul g w).symm]; exact points_frac hz g
  have hN : 2 ≤ d^2*n := hn'.trans (Nat.le_mul_of_pos_left _ (pow_pos hd 2))
  have hp := weighted_gap hN hm hu (by rwa [hj])
  let t := scale e n
  have ht : 1 ≤ t := Real.one_le_exp (by positivity)
  let v := Real.exp (2*Real.pi*u.im)
  have hgap : t^(d*e) ≤ 3*(↑(d^2*n):ℝ)*(t^(d*e)-v^e) := by
    have hh := exp_gap (show 1 ≤ (↑(d^2*n):ℝ) by exact_mod_cast one_le_two.trans hN)
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) u.im_pos.le)) hp
    have ht' : t^(d*e) = Real.exp (Real.pi * Real.sqrt (↑(d^2*n : ℕ))) := by
      rw [scaled_exp,Nat.mul_comm d e,pow_mul,scale_pow he]
    have hv' : v^e = Real.exp (Real.pi*((e:ℝ)*(2*u.im))) := by
      unfold v
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rwa [ht',hv']
  have h₁ : |‖modulus n‖-t^e| ≤ D := by rw [scale_pow he]; exact hn
  have h₂ : ‖J z+768‖ ≤ v+D := by rw [← hj]; exact hfd u hg
  have h₃ : D ≤ t := (le_mul_of_one_le_right hD (by exact_mod_cast one_le_two.trans hn')).trans hD'.le
  have hl := force_large hd he ht hD h₃ (Real.exp_pos _).le h₁ h₂
    (fun hx hy => h _ ht _ _ hx hy hF) (by positivity) hgap
  change t ≤ 3*(↑(d^2*n):ℝ)*B at hl
  rw [Nat.cast_mul,Nat.cast_pow] at hl
  exact hB.not_ge (by linarith only [hl])

end
end ZilberPink.Legendre.CuspBalance
