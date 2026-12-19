import ZilberPink.CMShiftExactNome
import ZilberPink.CMShiftExactGap
import ZilberPink.CMShiftExactFactors
import ZilberPink.CMShiftExactMotion
import ZilberPink.LegendreModularOrbits

/-!
# Ruling out simultaneous exceptional parameters at a common cusp
-/

namespace ZilberPink.Legendre.CM

open Delta
noncomputable section

private theorem opposite_lifts {u : ℂ} (h₀ : u ≠ 0) (h : ‖u‖ ≤ 31/100) :
    ∃ z w : ℂ, 0 < z.im ∧ 0 < w.im ∧ J z+768=jInvariant u ∧ J w+768=jInvariant (-u) ∧
      ∀ A : MatZ, 0 < A.det → diskDist (frac A z) (frac A w) ≤ (45/100)*‖u‖ := by
  have aux (v : ℂ) (hv : 0 ≤ v.re) (hn : v ≠ 0) (he : ‖v‖ = ‖u‖) :
      ∃ z w : ℂ, 0 < z.im ∧ 0 < w.im ∧ J z+768=jInvariant v ∧ J w+768=jInvariant (-v) ∧
        ∀ A : MatZ, 0 < A.det → diskDist (frac A z) (frac A w) ≤ (45/100)*‖u‖ := by
    obtain ⟨hz,hw,hl⟩ := opposite_periods hn hv (he.le.trans h)
    have h₁ : -v ≠ 1 := by
      intro hh
      have ht := congrArg norm hh
      rw [norm_neg,norm_one,he] at ht
      linarith only [ht,h]
    rw [he] at hl
    exact ⟨_,_,tau_upper hz.1 hz.2,tau_upper hw.1 hw.2,J_tau hz,
      (J_tau hw).trans (jInvariant_T (neg_ne_zero.mpr hn) h₁),hl⟩
  by_cases hu : 0 ≤ u.re
  · exact aux u hu h₀ rfl
  obtain ⟨z,w,hz,hw,he,he',hh⟩ := aux (-u) (by simp only [Complex.neg_re]; linarith only [hu])
    (neg_ne_zero.mpr h₀) (norm_neg u)
  rw [neg_neg] at he'
  exact ⟨w,z,hw,hz,he',he,fun A hA => (diskDist_comm _ _).le.trans (hh A hA)⟩

theorem exclude_shared {m n : ℕ} (hm : 7 ≤ m) (hn : n ≤ m) (hp : principal m ∈ Points m)
    {u v : ℂ} (h₀ : u ≠ 0) (hu : ‖u‖ ≤ 19*‖nome (principal m)‖) (hv : v ∈ Points n)
    (ha : J (principal m)+768 = jInvariant u) (hb : J v+768 = jInvariant (-u)) : False := by
  have hh : ‖u‖ ≤ 31/100 := by linarith only [hu,norm_nome_seven hm]
  obtain ⟨z,w,hz,hw,hj,hj',hl⟩ := opposite_lifts h₀ hh
  obtain ⟨A,hA⟩ := (J_eq_iff (points_upper hp) hz).mp (add_right_cancel (ha.trans hj.symm))
  have hd := hl A (by rw [A.property]; exact zero_lt_one)
  rw [hA] at hd
  have hw' := points_of_J_eq hw hv (add_right_cancel (hj'.trans hb.symm))
  have ht : diskDist (principal m) (frac A w) * m < 1 := by
    linarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg m : (0:ℝ) ≤ m),
      mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg m : (0:ℝ) ≤ m),norm_nome_index hm]
  have hq := eq_principal_of_close hm hn hp (points_frac hw' A) ht
  apply jInvariant_neg_ne h₀ hh
  rw [← ha,← hq,modular_J.frac A hw,hj']

end
end ZilberPink.Legendre.CM
