import ZilberPink.FrickeSpinAction

/-!
# The scalar part of words in two unit quaternions
-/

namespace ZilberPink.Fuchsian.FrickeSpin

open Set Quaternion
noncomputable section

private theorem pull_left (a b : H) (c : ℂ) : (c • a)*b = c • (a*b) := by
  ext <;> simp <;> ring

private theorem pull_right (a b : H) (c : ℂ) : a*(c • b) = c • (a*b) := by
  ext <;> simp <;> ring

theorem star_formula (q : H) : star q = (2*q.re) • (1 : H) - q := by
  ext <;> simp
  ring

private theorem repeat_quat (q : H) (hq : normSq q = 1) : q*q = (2*q.re) • q - 1 := by
  have he : star q * q = 1 := by rw [star_mul_self,hq,Quaternion.coe_one]
  rw [star_formula,sub_mul,pull_left,one_mul] at he
  rw [← he]
  abel

private theorem swap_quat (q p : H) :
    p*q = (2*q.re) • p + (2*p.re) • q + (2*(q*p).re-4*q.re*p.re) • (1 : H) - q*p := by
  ext <;> simp <;> ring

private theorem triple (q p : H) (hp : normSq p = 1) : p*q*p = (2*(q*p).re) • p - star q := by
  have he : p * star (q*p) = star q := by rw [star_mul,← mul_assoc,self_mul_star,hp,Quaternion.coe_one,one_mul]
  rw [star_formula,mul_sub,pull_right,mul_one,← mul_assoc] at he
  rw [← he]
  abel

def Algebraic (q p u : H) : Prop :=
  IsAlgebraic ℚ u.re ∧ IsAlgebraic ℚ (u*q).re ∧ IsAlgebraic ℚ (u*p).re ∧ IsAlgebraic ℚ (u*q*p).re

private theorem two : IsAlgebraic ℚ (2:ℂ) := by
  rw [← one_add_one_eq_two]
  exact isAlgebraic_one.add isAlgebraic_one

theorem Algebraic.star_step {q p u v : H} (h : Algebraic q p u) (hv : Algebraic q p (u*v))
    (ha : IsAlgebraic ℚ v.re) : Algebraic q p (u*star v) := by
  unfold Algebraic
  simp only [star_formula,mul_sub,sub_mul,pull_right,pull_left,mul_one,re_sub,re_smul,smul_eq_mul]
  have hh := two.mul ha
  exact ⟨(hh.mul h.1).sub hv.1,(hh.mul h.2.1).sub hv.2.1,
    (hh.mul h.2.2.1).sub hv.2.2.1,(hh.mul h.2.2.2).sub hv.2.2.2⟩

theorem Algebraic.first {q p u : H} (h : Algebraic q p u) (hq : normSq q = 1) (ha : IsAlgebraic ℚ q.re) :
    Algebraic q p (u*q) := by
  refine ⟨h.2.1,?_,h.2.2.2,?_⟩
  · rw [mul_assoc,repeat_quat q hq,mul_sub,mul_one,pull_right,re_sub,re_smul,smul_eq_mul]
    exact ((two.mul ha).mul h.2.1).sub h.1
  rw [mul_assoc u q q,repeat_quat q hq,mul_sub,mul_one,pull_right,sub_mul,pull_left,re_sub,re_smul,smul_eq_mul]
  exact ((two.mul ha).mul h.2.2.2).sub h.2.2.1

theorem Algebraic.second {q p u : H} (h : Algebraic q p u) (hp : normSq p = 1) (ha : IsAlgebraic ℚ q.re)
    (hb : IsAlgebraic ℚ p.re) (hc : IsAlgebraic ℚ (q*p).re) : Algebraic q p (u*p) := by
  refine ⟨h.2.2.1,?_,?_,?_⟩
  · rw [mul_assoc,swap_quat q p,mul_sub,mul_add,mul_add,pull_right,pull_right,pull_right,mul_one,← mul_assoc u q p]
    simp only [re_sub,re_add,re_smul,smul_eq_mul]
    have hf : IsAlgebraic ℚ (4:ℂ) := by rw [show (4:ℂ)=2*2 by norm_num];exact two.mul two
    have ht := (two.mul hc).sub ((hf.mul ha).mul hb)
    exact ((((two.mul ha).mul h.2.2.1).add ((two.mul hb).mul h.2.1)).add (ht.mul h.1)).sub h.2.2.2
  · rw [mul_assoc,repeat_quat p hp,mul_sub,mul_one,pull_right,re_sub,re_smul,smul_eq_mul]
    exact ((two.mul hb).mul h.2.2.1).sub h.1
  rw [mul_assoc u p q,mul_assoc u (p*q) p,triple q p hp,star_formula]
  simp only [mul_sub,pull_right,mul_one,re_sub,re_smul,smul_eq_mul]
  exact ((two.mul hc).mul h.2.2.1).sub (((two.mul ha).mul h.1).sub h.2.1)

end
end ZilberPink.Fuchsian.FrickeSpin
