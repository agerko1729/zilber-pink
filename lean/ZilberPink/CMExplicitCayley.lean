import ZilberPink.CMSeparateNorm

/-!
# Distance from the square lattice in the unit disk

For a quadratic point the square of the disk radius satisfies an
identity involving the squared modulus of the defining polynomial at i.
-/

namespace ZilberPink.Legendre.CM

open Complex
noncomputable section

def disk (z : ℂ) : ℂ := (z-I)/(z+I)

theorem ne_neg_I {z : ℂ} (hz : 0 < z.im) : z + I ≠ 0 := by
  intro he
  have h := congrArg im he
  simp only [add_im,I_im,zero_im] at h
  linarith only [h,hz]

theorem analytic_disk {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ disk z :=
  (analyticAt_id.sub analyticAt_const).div (analyticAt_id.add analyticAt_const) (ne_neg_I hz)

private theorem norm_pm (z : ℂ) :
    ‖z+I‖^2 = ‖z‖^2+1+2*z.im ∧ ‖z-I‖^2 = ‖z‖^2+1-2*z.im := by
  simp only [Complex.sq_norm,normSq_apply,add_re,sub_re,add_im,sub_im,I_re,I_im]
  constructor <;> ring

theorem norm_disk {z : ℂ} (hz : 0 < z.im) : ‖disk z‖ ≤ 1 := by
  rw [disk,norm_div,div_le_one (norm_pos_iff.mpr (ne_neg_I hz))]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by rw [(norm_pm z).1,(norm_pm z).2]; linarith only [hz])

variable {z : ℂ} {a b c : ℤ} {m : ℕ}

private theorem norm_sq_root (h : Equation m z a b c) : (a:ℝ) * ‖z‖^2 = c := by
  have he := (eq_div_iff (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0)
    (Int.cast_ne_zero.mpr h.pos.ne'))).mp h.eq_root
  have hb := congrArg re he
  simp [Complex.mul_im,Complex.mul_re] at hb
  have hr := congrArg re h.root
  simp [pow_two,Complex.mul_re,Complex.mul_im] at hr
  rw [Complex.sq_norm,normSq_apply]
  linear_combination z.re*hb - hr

theorem Equation.disk_eq (h : Equation m z a b c) :
    (↑((a-c)^2+b^2):ℝ)*(1-‖disk z‖^2)^2 = 4*‖disk z‖^2*m := by
  let r := ‖disk z‖^2
  let k : ℝ := a+c
  let s := Real.sqrt m
  have hs : s^2 = m := Real.sq_sqrt (Nat.cast_nonneg _)
  have hp : (a:ℝ)*‖z+I‖^2 = k+s := by
    rw [(norm_pm z).1,show s=2*(a:ℝ)*z.im from h.sqrt_eq]
    unfold k
    linarith only [norm_sq_root h]
  have hn : (a:ℝ)*‖z-I‖^2 = k-s := by
    rw [(norm_pm z).2,show s=2*(a:ℝ)*z.im from h.sqrt_eq]
    unfold k
    linarith only [norm_sq_root h]
  have hh : r*(k+s) = k-s := by
    rw [← hp,← hn]
    unfold r disk
    rw [norm_div,div_pow]
    field_simp [norm_ne_zero_iff.mpr (ne_neg_I h.upper)]
  have hk : (↑((a-c)^2+b^2):ℝ) = k^2-s^2 := by
    have hd : 4*(a:ℝ)*c-b^2 = m := by exact_mod_cast h.discr
    unfold k
    push_cast
    linarith only [hd,hs]
  change (↑((a-c)^2+b^2):ℝ)*(1-r)^2 = 4*r*m
  rw [hk,← hs]
  linear_combination -(k*(1-r)+s*(1+r))*hh

theorem Equation.at_I_pos (h : Equation m z a b c) (hz : z ≠ I) :
    1 ≤ (a-c)^2+b^2 := by
  have hn := h.quad_ne (w := I) (by simp) hz.symm
  by_contra! hl
  have h₀ : (a-c)^2+b^2 ≤ 0 := by omega
  have hb : b = 0 := sq_eq_zero_iff.mp (by linarith only [h₀,sq_nonneg (a-c),sq_nonneg b])
  have hc : a-c = 0 := sq_eq_zero_iff.mp (by linarith only [h₀,sq_nonneg (a-c),sq_nonneg b])
  exact hn (by simp [quad,hb,sub_eq_zero.mp hc])

end
end ZilberPink.Legendre.CM
