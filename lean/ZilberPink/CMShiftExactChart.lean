import ZilberPink.CMShiftExactDistance
import ZilberPink.CMExplicitDisk

/-!
# A disk of parameters for comparing two periods at a shared cusp
-/

namespace ZilberPink.Legendre.CM

open Complex
open scoped ComplexConjugate
noncomputable section

def rightChart (s z : ℂ) := (s+conj s*z)/(1-z)

def cutChart (s : ℂ) := s^2/(1+s^2)

theorem rightChart_mem {s z : ℂ} (hs : 0 < s.re) (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (rightChart s) z ∧ 0 < (rightChart s z).re := by
  have hn : 1-z ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he,norm_one] at hz
    exact hz.false
  refine ⟨(analyticAt_const.add (analyticAt_const.mul analyticAt_id)).div
    (analyticAt_const.sub analyticAt_id) hn,?_⟩
  have hq : (rightChart s z).re = s.re*(1-‖z‖^2)/normSq (1-z) := by
    simp only [rightChart,div_re,add_re,sub_re,add_im,sub_im,Complex.sq_norm,normSq_apply,conj_re,
      conj_im,one_re,one_im,Complex.mul_re,Complex.mul_im]
    ring
  rw [hq]
  exact div_pos (mul_pos hs (by nlinarith only [hz,norm_nonneg z])) (normSq_pos.mpr hn)

theorem cutChart_mem {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ cutChart s ∧ cutChart s ∈ cut := by
  have hn : 1+s^2 ≠ 0 := by
    intro he
    have hi := congrArg im he
    simp [pow_two,Complex.mul_im] at hi
    have he' : s.im = 0 := (mul_eq_zero.mp (by linarith only [hi] : s.re * s.im = 0)).resolve_left hs.ne'
    have hr := congrArg re he
    simp [pow_two,Complex.mul_re,he'] at hr
    linarith only [hr,sq_nonneg s.re]
  refine ⟨(analyticAt_id.pow 2).div (analyticAt_const.add (analyticAt_id.pow 2)) hn,?_⟩
  let x := cutChart s
  have he : x*(1+s^2) = s^2 := div_mul_cancel₀ _ hn
  change x ∈ cut
  rw [mem_cut]
  by_cases hi : x.im = 0
  swap
  · exact Or.inr hi
  left
  have hx : x.re ≠ 1 := by
    intro h
    have ht : x = 1 := Complex.ext h hi
    rw [ht,one_mul] at he
    exact one_ne_zero (by linear_combination he : (1:ℂ) = 0)
  have h₀ : s.im = 0 := by
    have hh := congrArg im he
    simp only [pow_two,Complex.mul_im,add_im,one_im,hi,zero_mul,add_zero,zero_add] at hh
    have h : ((x.re-1)*s.re)*s.im = 0 := by linarith only [hh]
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (sub_ne_zero.mpr hx) hs.ne')
  have hr := congrArg re he
  simp only [pow_two,Complex.mul_re,add_re,one_re,h₀,hi,zero_mul,sub_zero] at hr
  have hp : 0 < 1+s.re^2 := by positivity
  constructor
  · apply pos_of_mul_pos_left _ hp.le
    linarith only [hr,sq_pos_of_pos hs]
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [hr]

theorem cutChart_schwarz {s t : ℂ} (hs : 0 < s.re) (ht : ‖t‖ < 1)
    {A : MatZ} (hA : 0 < A.det) :
    diskDist (frac A (tau (cutChart (rightChart s t)))) (frac A (tau (cutChart s))) ≤ ‖t‖ := by
  let f := fun z => frac A (tau (cutChart (rightChart s z)))
  have ha (z : ℂ) (hz : ‖z‖ < 1) : AnalyticAt ℂ f z ∧ 0 < (f z).im := by
    obtain ⟨h₁,h₂⟩ := rightChart_mem hs hz
    obtain ⟨h₃,h₄⟩ := cutChart_mem h₂
    have h₅ := tau_upper h₄.1 h₄.2
    have h := ((analytic_frac hA h₅).comp (analytic_tau h₄)).comp h₃
    exact ⟨h.comp h₁,frac_pos hA h₅⟩
  simpa only [f,show rightChart s 0=s by simp [rightChart]] using diskDist_schwarz ha ht

end
end ZilberPink.Legendre.CM
