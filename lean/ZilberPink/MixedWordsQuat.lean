import ZilberPink.FrickeSpinWords

/-!
# Scalar identities for three unit quaternions
-/

namespace ZilberPink.Fuchsian.MixedWords

open Quaternion FrickeSpin
noncomputable section

theorem pull_left (a b : H) (c : ℂ) : (c • a)*b = c • (a*b) := by
  ext <;> simp <;> ring

theorem pull_right (a b : H) (c : ℂ) : a*(c • b) = c • (a*b) := by
  ext <;> simp <;> ring

theorem re_comm (a b : H) : (a*b).re = (b*a).re := by simp;ring

theorem re_reverse (a b : H) : (a*star b).re = 2*b.re*a.re-(a*b).re := by
  rw [star_formula,mul_sub,pull_right,mul_one,re_sub,re_smul,smul_eq_mul]

theorem re_switch (a b c : H) :
    (a*b*c).re+(a*c*b).re = 2*(a.re*(b*c).re+b.re*(a*c).re+c.re*(a*b).re)-4*a.re*b.re*c.re := by
  simp
  ring

theorem sandwich (a b : H) (ha : normSq a = 1) :
    a*b*a = (2*(a*b).re) • a - star b := by
  have h : star (a*b)*a = star b := by rw [star_mul,mul_assoc,star_mul_self,ha,Quaternion.coe_one,mul_one]
  rw [star_formula,sub_mul,pull_left,one_mul] at h
  rw [← h];abel

theorem re_square (a : H) (ha : normSq a = 1) : (a*a).re = 2*a.re^2-1 := by
  have h := re_reverse a a
  rw [self_mul_star,ha,Quaternion.coe_one,Quaternion.re_one] at h
  linear_combination h

theorem re_triple (a b c : H) (hb : normSq b = 1) :
    (a*b*c*b).re = 2*(b*c).re*(a*b).re-2*c.re*a.re+(a*c).re := by
  rw [mul_assoc a b c,mul_assoc a (b*c) b,sandwich b c hb,mul_sub,pull_right,re_sub,re_smul,smul_eq_mul,re_reverse]
  ring

theorem re_conj (a b : H) (ha : normSq a = 1) : (a*b*star a).re = b.re := by
  rw [re_comm,← mul_assoc,star_mul_self,ha,Quaternion.coe_one,one_mul]

theorem re_exchange (a b c : H) (ha : normSq a = 1) :
    (c*a*star b*star a).re =
      2*(a*b).re*(a*c).re+(b*c).re-2*a.re*(a*b*c).re := by
  have h : (c*a*star b*star a).re = 2*b.re*c.re-(c*a*b*star a).re := by
    rw [star_formula b,mul_sub,pull_right,mul_one,sub_mul,pull_left,re_sub,re_smul,smul_eq_mul,
      mul_assoc c a (star a),self_mul_star,ha,Quaternion.coe_one,mul_one]
  rw [h,re_reverse,re_triple c a b ha,re_comm c a,re_comm c b,mul_assoc c a b,re_comm c (a*b)]
  ring

theorem re_circuit (a b : H) (ha : normSq a = 1) (hb : normSq b = 1) :
    (a*b*star a*star b).re = 2*(a.re^2+b.re^2+(a*b).re^2)-4*a.re*b.re*(a*b).re-1 := by
  rw [re_exchange b a a hb,re_comm b a,re_square a ha]
  have h : (b*a*a).re = 2*a.re*(a*b).re-b.re := by
    have k := re_reverse (b*a) a
    rw [mul_assoc b a (star a),self_mul_star,ha,Quaternion.coe_one,mul_one,re_comm b a] at k
    linear_combination k
  rw [h];ring

theorem re_product (a b c : H) (ha : normSq a = 1) (hb : normSq b = 1) (hc : normSq c = 1) :
    (a*b*c).re*(a*c*b).re =
      2*(b*c).re*(a*b).re*(a*c).re+(a*b).re^2+(a*c).re^2+(b*c).re^2
      -2*a.re*b.re*(a*b).re-2*a.re*c.re*(a*c).re-2*b.re*c.re*(b*c).re
      +a.re^2+b.re^2+c.re^2-1 := by
  have hs := re_reverse (a*b*c) (a*c*b)
  have hl : (a*b*c*star (a*c*b)).re = (b*c*star b*star c).re := by
    rw [show a*b*c*star (a*c*b) = a*(b*c*star b*star c)*star a by simp only [star_mul,mul_assoc],re_conj _ _ ha]
  have hr : (a*b*c*(a*c*b)).re = 2*(a*c).re*(a*b*c*b).re-(a*b*star a*b).re := by
    rw [show a*b*c*(a*c*b) = a*b*(c*a*c)*b by simp only [mul_assoc],sandwich _ _ hc,re_comm c a,mul_sub,pull_right,
      sub_mul,pull_left,re_sub,re_smul,smul_eq_mul]
  rw [hl,hr,re_circuit b c hb hc,re_triple a b c hb,re_triple a b (star a) hb,re_reverse b a,re_comm b a,
    self_mul_star,ha,Quaternion.coe_one,Quaternion.re_one,Quaternion.re_star] at hs
  linear_combination -(1/2:ℂ)*hs

end
end ZilberPink.Fuchsian.MixedWords
