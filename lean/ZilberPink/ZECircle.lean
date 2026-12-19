import ZilberPink.ZESector

/-!
# A circle through both overlap components

The oriented loop starts on the upper ray, follows
the left sector to the lower ray and returns along
the right sector.
-/

namespace ZilberPink.Energy.Hermitian

open Set

noncomputable def around (p : ℂ) (r t : ℝ) : ℂ :=
  p + (r : ℂ) * Complex.I * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

variable {F Ω : Type*} [TopologicalSpace Ω] (X : FlatCover F Ω) (p : ℂ) (r : ℝ)

def PeripheralLoopAt (q : Ω) (a : F) : Prop :=
  ∃ γ : Path q (X.deck a q), ∀ t, X.z (γ t) = around p r t.val

def PeripheralLoop (a : F) : Prop := ∃ q, PeripheralLoopAt X p r q a

namespace EndAngle

theorem continuous_around : Continuous (around p r) := by unfold around; fun_prop

theorem around_zero : around p r 0 = p + (r : ℂ) * Complex.I := by simp [around]

theorem around_half : around p r (1 / 2) = p - (r : ℂ) * Complex.I := by
  rw [around,show 2 * Real.pi * (1 / 2) = Real.pi by ring,Complex.exp_pi_mul_I,mul_neg_one,sub_eq_add_neg]

theorem around_one : around p r 1 = around p r 0 := by
  rw [around,around_zero,mul_one,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I,mul_one]

theorem around_re (t : ℝ) : (around p r t - p).re = -(r * Real.sin (2 * Real.pi * t)) := by
  rw [around,add_sub_cancel_left,Complex.mul_re,Complex.exp_ofReal_mul_I_im]
  simp

variable {r} (hr : 0 < r)

include hr

theorem around_norm (t : ℝ) : ‖around p r t - p‖ = r := by
  simp [around,Complex.norm_exp,Real.norm_eq_abs,hr.le]

theorem around_upper : around p r 0 - p ∈ lobe 1 := by simp [around_zero,lobe,hr]

theorem around_lower : around p r (1 / 2) - p ∈ lobe (-1) := by
  rw [around_half]
  simp [lobe,hr]

theorem around_left {t : ℝ} (ht : t ∈ Icc 0 (1/2)) : around p r t - p ∈ sector (-1) := by
  have h : 0 ≤ Real.sin (2 * Real.pi * t) := Real.sin_nonneg_of_mem_Icc
    ⟨mul_nonneg (by positivity) ht.1,by nlinarith [ht.2,Real.pi_pos]⟩
  have hn : around p r t - p ≠ 0 := norm_pos_iff.mp ((around_norm p hr t).symm ▸ hr)
  rcases sectors hn with he | he
  · simp only [sector,mem_setOf_eq,one_mul,neg_one_mul,around_re] at he ⊢
    linarith [mul_nonneg hr.le h]
  exact he

theorem around_right {t : ℝ} (ht : t ∈ Icc (1/2) 1) : around p r t - p ∈ sector 1 := by
  have h : Real.sin (2 * Real.pi * t) ≤ 0 := by
    rw [← sub_add_cancel (2 * Real.pi * t) Real.pi,Real.sin_add_pi,neg_nonpos]
    apply Real.sin_nonneg_of_mem_Icc
    constructor <;> nlinarith [ht.1,ht.2,Real.pi_pos]
  have hn : around p r t - p ≠ 0 := norm_pos_iff.mp ((around_norm p hr t).symm ▸ hr)
  rcases sectors hn with he | he
  · exact he
  simp only [sector,mem_setOf_eq,one_mul,neg_one_mul,around_re] at he ⊢
  linarith [mul_nonpos_of_nonneg_of_nonpos hr.le h]

end EndAngle
end ZilberPink.Energy.Hermitian
