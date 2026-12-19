import ZilberPink.DiskObstructionSection

/-!
# Integral tests for two real moments
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

variable {n : ℕ} {f : Vec n → ℝ} {u v w a b c : ℝ}

def Effective (f : Vec n → ℝ) (v b : ℝ) : Prop :=
  ∃ (m : ℕ) (p : ZPoly n), 0 < m ∧ p ≠ 0 ∧ p.totalDegree ≤ m ∧
    ∀ z, ‖MvPolynomial.eval z (cast n p)‖ ≤ Real.exp (m*(fs z/2+b-v*f z))

theorem fs_nonneg (z : Vec n) : 0 ≤ fs z :=
  Real.log_nonneg (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem effective_zero (f : Vec n → ℝ) : Effective f 0 0 := by
  refine ⟨1,1,by omega,one_ne_zero,by simp,fun z => ?_⟩
  simp only [map_one,norm_one,Nat.cast_one,one_mul,add_zero,zero_mul,sub_zero,Real.one_le_exp_iff]
  linarith [fs_nonneg z]

theorem Effective.mono (h : Effective f u a) (he : ∀ z, a-u*f z ≤ b-v*f z) : Effective f v b := by
  obtain ⟨m,p,hm,hp,hd,h⟩ := h
  refine ⟨m,p,hm,hp,hd,fun z => (h z).trans (Real.exp_le_exp.mpr ?_)⟩
  exact mul_le_mul_of_nonneg_left (by linarith [he z]) (Nat.cast_nonneg _)

theorem product_degree {p q : ZPoly n} {d e : ℕ} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ e) (k l : ℕ) :
    (p^k * q^l).totalDegree ≤ k*d+l*e := by
  refine (MvPolynomial.totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hp)
  exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hq)

theorem product_norm {p q : ZPoly n} {A B : ℝ} {z : Vec n} (hp : ‖MvPolynomial.eval z (cast n p)‖ ≤ Real.exp A)
    (hq : ‖MvPolynomial.eval z (cast n q)‖ ≤ Real.exp B) (k l : ℕ) :
    ‖MvPolynomial.eval z (cast n (p^k*q^l))‖ ≤ Real.exp (k*A+l*B) := by
  simp only [map_mul,map_pow,norm_mul,norm_pow,Real.exp_add,Real.exp_nat_mul]
  gcongr

theorem Effective.combine (h : Effective f u a) (h' : Effective f w c) {k l : ℕ} (hk : 0 < k)
    (he : ∀ z, k*(a-u*f z)+l*(c-w*f z) ≤ ((k:ℝ)+l)*(b-v*f z)) : Effective f v b := by
  obtain ⟨d,p,hd,hp,hp',h⟩ := h
  obtain ⟨e,q,he',hq,hq',h'⟩ := h'
  refine ⟨(k+l)*d*e,p^(k*e)*q^(l*d),by positivity,mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hq),?_,?_⟩
  · exact (product_degree hp' hq' _ _).trans_eq (by ring)
  intro z
  refine (product_norm (h z) (h' z) _ _).trans (Real.exp_le_exp.mpr ?_)
  push_cast
  linarith only [mul_le_mul_of_nonneg_right (he z) (show 0 ≤ (d:ℝ)*e by positivity)]

end
end ZilberPink.Precision.DiskMoments
