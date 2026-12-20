import ZilberPink.LegendreTransition

/-! Two locally constant sign choices from square roots on each Legendre chart. -/

namespace ZilberPink.Legendre.NeatMarker

open Function Set Filter
open scoped Topology
noncomputable section

def sign (x : ℝ) : ℤ := if 0 < x then 0 else 2

theorem sign_zero_or_two (x : ℝ) : sign x = 0 ∨ sign x = 2 := by
  unfold sign
  split_ifs <;> simp

theorem near_sign {x : ℝ} (h : x ≠ 0) : ∀ᶠ y in 𝓝 x, sign y = sign x := by
  rcases h.lt_or_gt with h | h
  · exact (eventually_lt_nhds h).mono fun y hy => by simp [sign,not_lt_of_ge h.le,not_lt_of_ge hy.le]
  exact (eventually_gt_nhds h).mono fun y hy => by simp [sign,h,hy]

theorem sign_mul {a b u : ℝ} (h : 2*a*b = u) (hu : u ≠ 0) :
    sign b = if 0 < u then sign a else 2 - sign a := by
  rcases hu.lt_or_gt with hn | hp
  · have he : a*b < 0 := by linarith
    rcases mul_neg_iff.mp he with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
      simp [sign,ha,hb,not_lt_of_ge hn.le,not_lt_of_ge ha.le,not_lt_of_ge hb.le]
  have he : 0 < a*b := by linarith
  rcases mul_pos_iff.mp he with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    simp [sign,ha,hb,hp,not_lt_of_ge ha.le,not_lt_of_ge hb.le]

def firstSign (i : Patch) (x : ℂ) : ℝ := if i = .left then x.im else x.re
def secondSign (i : Patch) (x : ℂ) : ℝ := if i = .right then -x.im else x.re

theorem signs_ne {i : Patch} {z a b : ℂ} (h : z ∈ i.region) (ha : a^2 = z) (hb : b^2 = 1 - z) :
    firstSign i a ≠ 0 ∧ secondSign i b ≠ 0 := by
  have ha' := congrArg Complex.im ha
  have hb' := congrArg Complex.im hb
  have ha'' := congrArg Complex.re ha
  have hb'' := congrArg Complex.re hb
  simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.one_im,Complex.one_re,zero_sub] at ha' hb' ha'' hb''
  cases i <;> simp [Patch.region,mem_cut] at h <;> simp [firstSign,secondSign]
  all_goals
    rcases h with h | h
    · constructor <;> intro h' <;> simp only [h',zero_mul,mul_zero] at ha' hb' ha'' hb'' <;> nlinarith [sq_nonneg a.im,sq_nonneg a.re,sq_nonneg b.re,sq_nonneg b.im]
    constructor <;> intro h' <;> apply h <;> simp only [h',zero_mul,mul_zero] at ha' hb' ha'' hb'' <;> linarith

theorem near_signs {i : Patch} {z a b : ℂ} (h : z ∈ i.region) (ha : a^2 = z) (hb : b^2 = 1 - z) :
    (∀ᶠ x in 𝓝 a, sign (firstSign i x) = sign (firstSign i a)) ∧
    (∀ᶠ x in 𝓝 b, sign (secondSign i x) = sign (secondSign i b)) := by
  have hf : Continuous (firstSign i) := by unfold firstSign; split_ifs <;> fun_prop
  have hg : Continuous (secondSign i) := by unfold secondSign; split_ifs <;> fun_prop
  obtain ⟨hi,hj⟩ := signs_ne h ha hb
  exact ⟨(hf.tendsto a).eventually (near_sign hi),(hg.tendsto b).eventually (near_sign hj)⟩

end
end ZilberPink.Legendre.NeatMarker
