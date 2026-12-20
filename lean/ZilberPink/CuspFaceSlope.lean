import ZilberPink.CuspFaceForm

/-!
# A finite set of possible orders of simultaneous escape
-/

namespace ZilberPink.Legendre.CuspFace

open Filter Set Polynomial AtInfinity
open scoped Topology
noncomputable section

def slopes (P : Bivar) := Finset.Icc 1 P.natDegree ×ˢ Finset.Icc 1 (CuspBalance.innerDegree P)

theorem slopes_pos {P : Bivar} {a : ℕ × ℕ} (h : a ∈ slopes P) : 0 < a.1 ∧ 0 < a.2 := by
  simp only [slopes,Finset.mem_product,Finset.mem_Icc] at h
  exact ⟨h.1.1,h.2.1⟩

private theorem large_gap {i j : ℕ × ℕ} (h : i ≠ j) (ha : i.1 ≤ j.1) (hb : i.2 ≤ j.2)
    {C u v : ℝ} (hc : 0 ≤ C) (hu : C < u) (hv : C < v) : C < order u v j - order u v i := by
  have h₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (hc.trans hu.le)
  have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (hc.trans hv.le)
  unfold order
  rcases eq_or_lt_of_le ha with he | he
  · have hh : (i.2:ℝ)+1 ≤ j.2 := by
      have hn : i.2 ≠ j.2 := fun H => h (Prod.ext he H)
      exact_mod_cast (show i.2+1 ≤ j.2 by omega)
    linarith only [h₁,hv,mul_le_mul_of_nonneg_right hh (hc.trans hv.le)]
  have hh : (i.1:ℝ)+1 ≤ j.1 := by exact_mod_cast he
  linarith only [h₂,hu,mul_le_mul_of_nonneg_right hh (hc.trans hu.le)]

private theorem select {P : Bivar} {i j : ℕ × ℕ} (hi : i ∈ terms P) (hj : j ∈ terms P) (h : i ≠ j)
    {C u v : ℝ} (hc : 0 ≤ C) (hu : C < u) (hv : C < v) (hg : |order u v i - order u v j| ≤ C) :
    ∃ a ∈ slopes P, |(a.1:ℝ)*u - a.2*v| ≤ C := by
  wlog hh : j.1 ≤ i.1 generalizing i j
  · exact this hj hi h.symm (by rwa [abs_sub_comm]) (le_of_not_ge hh)
  have hb : i.2 < j.2 := lt_of_not_ge fun hn =>
    (large_gap h.symm hh hn hc hu hv).not_ge ((le_abs_self _).trans hg)
  have ha : j.1 < i.1 := lt_of_not_ge fun hn =>
    (large_gap h hn hb.le hc hu hv).not_ge ((le_abs_self _).trans ((abs_sub_comm (order u v i) (order u v j)) ▸ hg))
  refine ⟨(i.1-j.1,j.2-i.2),?_,?_⟩
  · simp only [terms,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hi hj
    simp only [slopes,Finset.mem_product,Finset.mem_Icc]
    omega
  simp only [Nat.cast_sub ha.le,Nat.cast_sub hb.le]
  unfold order at hg
  convert hg using 2
  ring

structure Annulus (C : ℝ) (t v : ℂ) : Prop where
  large : 1 ≤ ‖t‖
  lower : Real.exp (-C) ≤ ‖v‖
  upper : ‖v‖ ≤ Real.exp C

private theorem parametrize {d e : ℕ} (he : 0 < e) {x y : ℂ} {C : ℝ} (hx : 1 < ‖x‖) (hy : 0 < ‖y‖)
    (h : |(d:ℝ)*Real.log ‖x‖ - e*Real.log ‖y‖| ≤ C) :
    ∃ t v, x = t^e ∧ y = v*t^d ∧ Annulus C t v := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq x he
  have h₁ : 1 ≤ ‖t‖ := by
    by_contra! hn
    rw [← ht,norm_pow] at hx
    exact hx.not_ge (pow_le_one₀ (norm_nonneg _) hn.le)
  have ht' := (zero_lt_one.trans_le h₁).ne'
  let v := y/t^d
  have hv : 0 < ‖v‖ := by rw [show ‖v‖ = ‖y‖/‖t‖^d by simp only [v,norm_div,norm_pow]]; positivity
  have heq : Real.log ‖v‖ = Real.log ‖y‖ - d*Real.log ‖t‖ := by
    unfold v
    rw [norm_div,norm_pow,Real.log_div hy.ne' (pow_ne_zero _ ht'),Real.log_pow]
  rw [← ht,norm_pow,Real.log_pow] at h
  have hm : |Real.log ‖v‖| ≤ C := calc
    _ ≤ (e:ℝ)*|Real.log ‖v‖| := le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast he)
    _ = |(d:ℝ)*(e*Real.log ‖t‖) - e*Real.log ‖y‖| := by
      rw [heq,abs_sub_comm (Real.log ‖y‖),← abs_of_nonneg (show (0:ℝ) ≤ e by positivity),← abs_mul]
      rw [abs_of_nonneg (show (0:ℝ) ≤ e by positivity)]
      congr 1
      ring
    _ ≤ _ := h
  refine ⟨t,v,ht.symm,(div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mp ht'))).symm,h₁,?_,?_⟩
  · rw [← Real.exp_log hv]
    exact Real.exp_le_exp.mpr (abs_le.mp hm).1
  rw [← Real.exp_log hv]
  exact Real.exp_le_exp.mpr (abs_le.mp hm).2

theorem exists_annulus {P : Bivar} (hP : P ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℂ, Real.exp C < ‖x‖ → Real.exp C < ‖y‖ → value P x y = 0 →
      ∃ a ∈ slopes P, ∃ t v, x = t^a.2 ∧ y = v*t^a.1 ∧ Annulus C t v := by
  obtain ⟨C,hC,h⟩ := exists_close_orders hP
  refine ⟨C,hC,fun x y hx hy hh => ?_⟩
  have hx' := (Real.exp_pos C).trans hx
  have hy' := (Real.exp_pos C).trans hy
  obtain ⟨i,hi,j,hj,hne,hg⟩ := h x y _ _ (Real.exp_log hx').symm (Real.exp_log hy').symm hh
  obtain ⟨a,ha,hg⟩ := select hi hj hne hC.le ((Real.lt_log_iff_exp_lt hx').mpr hx)
    ((Real.lt_log_iff_exp_lt hy').mpr hy) hg
  exact ⟨a,ha,parametrize (slopes_pos ha).2 ((Real.one_le_exp hC.le).trans_lt hx) hy' hg⟩

end
end ZilberPink.Legendre.CuspFace
