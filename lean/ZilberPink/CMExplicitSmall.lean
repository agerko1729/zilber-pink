import ZilberPink.CMExplicitInvariant
import ZilberPink.CMClassPoints
import ZilberPink.LegendreModularFiber

/-!
# The two positive indices below seven and their principal j-values
-/

namespace ZilberPink.Legendre

noncomputable section

theorem jInvariant_eq_zero {x : ℂ} (h₀ : x ≠ 0) (h₁ : x ≠ 1) :
    jInvariant x = 0 ↔ x^2-x+1 = 0 := by
  rw [jInvariant,div_eq_iff (mul_ne_zero (pow_ne_zero 2 h₀) (pow_ne_zero 2 (sub_ne_zero.mpr h₁.symm))),
    zero_mul,show 1-x+x^2=x^2-x+1 by ring]
  simp

namespace CM

theorem index_small {m : ℕ} {z : ℂ} (hz : z ∈ Points m) (hm : m < 7) : m = 3 ∨ m = 4 := by
  obtain ⟨a,b,c,h⟩ := hz
  have hd : 4*(a*c)-b^2 = m := by rw [← mul_assoc]; exact h.discr
  have hb : b^2 % 4 = 0 ∨ b^2 % 4 = 1 := by
    rw [pow_two,Int.mul_emod]
    rcases show b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 by omega with hv | hv | hv | hv <;> simp [hv]
  have := h.m_pos
  omega

theorem principal_four : principal 4 = Complex.I := by
  have he : Real.sqrt 4 = 2 := by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  norm_num [principal,he]

private theorem principal_three_eq {z : ℂ} (hz : 0 < z.im) (he : z^2-z+1=0) : z = principal 3 := by
  have hr : Equation 3 z 1 (-1) 1 := ⟨hz,by norm_num,by push_cast; linear_combination he,by norm_num⟩
  rw [hr.eq_root]
  norm_num [formRoot,principal]

end CM

theorem Delta.J_principal_three : J (CM.principal 3) + 768 = 0 := by
  obtain ⟨x,h₀,h₁,hx⟩ := exists_jInvariant 0
  have h := (jInvariant_eq_zero h₀ h₁).mp hx
  have hi : x.im ≠ 0 := by
    intro hn
    have hr := congrArg Complex.re h
    simp only [pow_two,Complex.add_re,Complex.sub_re,Complex.mul_re,hn,zero_mul,sub_zero,Complex.one_re,
      Complex.zero_re] at hr
    nlinarith only [hr,sq_nonneg (x.re-1/2)]
  have hc := cut_nonreal hi
  have ht : T x = S x := by
    apply (div_eq_iff (sub_ne_zero.mpr h₁)).mpr
    unfold S
    linear_combination h
  have hz := tau_upper hc.1 hc.2
  have hn : tau x ≠ 0 := by rintro he; simp [he] at hz
  have he := Delta.tau_T_or hi
  rw [ht,tau_S hc] at he
  rcases he with he | he <;> rw [div_eq_iff hn] at he
  · have hp := CM.principal_three_eq (Delta.add_one_pos hz) (by linear_combination -he)
    rw [← hp,Delta.modular_J.shift _ hz,Delta.J_tau hc,hx]
  have hp := CM.principal_three_eq hz (by linear_combination -he)
  rw [← hp,Delta.J_tau hc,hx]

end
end ZilberPink.Legendre
