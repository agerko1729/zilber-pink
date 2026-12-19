import ZilberPink.LegendreReciprocalCurve
import ZilberPink.LegendreModularOrbits

/-!
# Two simultaneous exceptional periods with j-invariant zero
-/

namespace ZilberPink.Legendre.Reciprocal

open Set Coordinates AffineLine
noncomputable section

variable {x : ℂ}

theorem avoids_of_root (h : x^2-x+1 = 0) : x ∉ poles := by
  intro ht
  simp only [poles,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> norm_num at h

theorem fixed_of_root (h : x^2-x+1 = 0) : F x = x := by
  apply (div_eq_iff (denom_F (avoids_of_root h))).mpr
  linear_combination -h

theorem exceptional_of_root (h : x^2-x+1 = 0) : x ∈ exceptional := by
  have hi : x.im ≠ 0 := by
    intro hn
    have hr := congrArg Complex.re h
    simp only [pow_two,Complex.add_re,Complex.sub_re,Complex.mul_re,hn,zero_mul,sub_zero,Complex.one_re,
      Complex.zero_re] at hr
    nlinarith [sq_nonneg (x.re-1/2)]
  have hc := cut_nonreal hi
  have ht : T x = S x := by
    apply (div_eq_iff (sub_ne_zero.mpr (cut_ne_one hc))).mpr
    unfold S
    linear_combination h
  have hz := tau_upper hc.1 hc.2
  have hn : tau x ≠ 0 := by rintro he; simp [he] at hz
  have he := Delta.tau_T_or hi
  rw [ht,tau_S hc] at he
  have hq : UpperCharts.QuadraticSlope (tau x) := by
    rcases he with he | he <;> rw [div_eq_iff hn] at he
    · refine ⟨-1,-1,?_⟩
      push_cast
      linear_combination -he
    refine ⟨1,-1,?_⟩
    push_cast
    linear_combination -he
  exact (exceptional_iff_singular_modulus (cut_ne_zero hc) (cut_ne_one hc)).mpr
    ⟨_,hz,hq,(Delta.J_tau hc).symm⟩

theorem simultaneous_of_root (h : x^2-x+1 = 0) :
    of x (avoids_of_root h) ∈ Parameter.simultaneous left right := by
  change x ∈ exceptional ∧ F x ∈ exceptional
  rw [fixed_of_root h]
  exact ⟨exceptional_of_root h,exceptional_of_root h⟩

theorem two_simultaneous :
    ∃ x ∈ Parameter.simultaneous left right, ∃ y ∈ Parameter.simultaneous left right, x ≠ y := by
  obtain ⟨x,h₀,h₁,hx⟩ := exists_jInvariant 0
  have h : x^2-x+1 = 0 := by
    have hh := (div_eq_iff (mul_ne_zero (pow_ne_zero 2 h₀)
      (pow_ne_zero 2 (sub_ne_zero.mpr h₁.symm)))).mp hx
    have he : 1-x+x^2 = 0 := by
      by_contra hn
      exact mul_ne_zero (by norm_num : (256:ℂ) ≠ 0) (pow_ne_zero 3 hn) (hh.trans (zero_mul _))
    linear_combination he
  have h' : (1-x)^2-(1-x)+1 = 0 := by linear_combination h
  refine ⟨_,simultaneous_of_root h,_,simultaneous_of_root h',fun he => ?_⟩
  have ht : x = 1-x := congrArg coord he
  exact (avoids (avoids_of_root h)).2.2.2.1 (by linear_combination ht/2)

end
end ZilberPink.Legendre.Reciprocal
