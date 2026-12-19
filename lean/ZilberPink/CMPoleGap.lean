import ZilberPink.CMClassPrincipal
import ZilberPink.CMSeparateNorm

/-!
# An integral gap in the squared imaginary part
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace CM

variable {m n : ℕ} {z : ℂ} {j : ℂ → ℂ}

/-- The discriminants need not be equal. -/
theorem Modular.height_gap (h : Modular j) (hn : z ∈ Points n) (hm : n ≤ m) (hM : 2 ≤ m)
    (hne : j z ≠ j (principal m)) : (2*z.im)^2+1 ≤ (m : ℝ) := by
  obtain ⟨a,b,c,he⟩ := hn
  have hp := he.upper
  have hs := he.sqrt_eq
  have hn' : (n : ℝ) ≤ m := Nat.cast_le.mpr hm
  have hN := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  by_cases ha : a = 1
  · subst a
    have ht : n < m := lt_of_le_of_ne hm (by
      intro ht
      obtain ⟨k,hk⟩ := he.exists_principal_shift
      have hi := h.frac (trans k) hp
      rw [frac_trans,hk,ht] at hi
      exact hne hi.symm)
    have hu : (n : ℝ)+1 ≤ m := by exact_mod_cast ht
    rw [hs] at hN
    norm_num at hN
    linarith
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast (show (2 : ℤ) ≤ a by have := he.pos; omega)
  have hl : 4*z.im ≤ Real.sqrt n := by rw [hs]; nlinarith only [ha',hp]
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 4*z.im) hl 2
  have hM' : (2 : ℝ) ≤ m := by exact_mod_cast hM
  nlinarith only [hh,hN,hM',hn']

theorem exp_gap {M y : ℝ} (hM : 1 ≤ M) (hy : 0 ≤ y) (hm : y^2+1 ≤ M) :
    Real.exp (Real.pi * Real.sqrt M) ≤
      3*M * (Real.exp (Real.pi * Real.sqrt M) - Real.exp (Real.pi*y)) := by
  let t := Real.sqrt M
  have ht : t^2 = M := Real.sq_sqrt (by linarith)
  have ht' : 0 ≤ t := Real.sqrt_nonneg _
  have hl : 0 ≤ t-y := by nlinarith
  have hb : t+y ≤ 2*M := by nlinarith
  have hg : 1 ≤ 2*M*(Real.pi*t - Real.pi*y) := by
    have hh := mul_le_mul_of_nonneg_right hb hl
    have hu := mul_le_mul_of_nonneg_right (show 1 ≤ Real.pi by linarith [Real.two_le_pi])
      (mul_nonneg (by linarith : 0 ≤ 2*M) hl)
    nlinarith only [hm,ht,hh,hu]
  let E := Real.exp (Real.pi*t)
  let F := Real.exp (Real.pi*y)
  have hF : 0 < F := Real.exp_pos _
  have hd : (Real.pi*t - Real.pi*y + 1)*F ≤ E := by
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (Real.pi*t - Real.pi*y)) hF.le
    rwa [Real.exp_sub,div_mul_cancel₀ _ hF.ne'] at he
  have h₁ := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*M by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hg hF.le
  have hh : F ≤ 2*M*(E-F) := by nlinarith only [h₁,h₂]
  have he : 0 ≤ E-F := by nlinarith only [hh,hF,hM]
  change E ≤ 3*M*(E-F)
  nlinarith only [hh,mul_le_mul_of_nonneg_right hM he]

end CM
end
end ZilberPink.Legendre
