import ZilberPink.CuspGeneralExp

/-!
# Degrees, denominators and conjugate bounds for reduced CM points
-/

namespace ZilberPink.Schneider

open Filter Set RatioLog
open scoped Topology
noncomputable section

open Legendre.CM UpperHalfPlane ModularGroup IntermediateField Polynomial

private theorem bounds {z : ℍ} {m : ℕ} {a b c : ℤ} (h : Equation m (z:ℂ) a b c) (hf : z ∈ fd) :
    |(b:ℝ)| ≤ a ∧ (a:ℝ) ≤ (m:ℝ)+1 := by
  have ha : (0:ℝ) < a := Int.cast_pos.mpr h.pos
  have ht := (eq_div_iff (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (Int.cast_ne_zero.mpr h.pos.ne'))).mp h.eq_root
  have hr := congrArg Complex.re ht
  simp [Complex.mul_re,Complex.mul_im] at hr
  have hz : |z.re| ≤ 1/2 := hf.2
  have hm : 1 ≤ 2*z.im := by nlinarith [three_le_four_mul_im_sq_of_mem_fd hf,z.im_pos]
  have hu : Real.sqrt (m:ℝ) ≤ (m:ℝ)+1 := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) m)]
  constructor
  · have hh : - (b:ℝ) = 2*z.re*a := by linarith only [hr]
    rw [← abs_neg,hh,abs_mul,abs_mul,abs_of_pos ha,abs_two]
    exact mul_le_of_le_one_left ha.le (by linarith)
  have hs : Real.sqrt m = 2*(a:ℝ)*z.im := h.sqrt_eq
  nlinarith only [hm,ha,hs,hu]

theorem bounded_reduced {m n : ℕ} (hm : m ≤ n) {z : ℍ} (hz : (z:ℂ) ∈ Points m) (hf : z ∈ fd) :
    Bounded (z:ℂ) 2 (width n) := by
  obtain ⟨a,b,c,h⟩ := hz
  lift a to ℕ using h.pos.le
  have ha : 0 < a := by exact_mod_cast h.pos
  obtain ⟨hb,hA⟩ := bounds h hf
  push_cast at hb hA
  let x : quad m := ⟨radical m,mem_adjoin_simple_self ℚ (radical m)⟩
  have hx : x^2 = -(m:quad m) := Subtype.ext (radical_sq m)
  let y := -(b:quad m)+x
  have he : ((y/(2*a):quad m):ℂ) = z := by
    rw [h.eq_root]
    rfl
  have hn : 1 ≤ n := h.m_pos.trans_le hm
  have hk : 2*(m+1) ≤ 2^width n := calc
    _ ≤ (n+1)^2 := by nlinarith
    _ ≤ (n+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := width_bound n
  have ha' : a ≤ m+1 := by exact_mod_cast hA
  refine ⟨quad m,inferInstance,y/(2*a),he,degree_quad m,2*a,by omega,by omega,?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel₀ _ (by exact_mod_cast (show 2*a ≠ 0 by omega))]
  have hi : IsIntegral ℤ x := IsIntegral.of_pow (by decide : 0<2)
    (hx.symm ▸ (show IsIntegral ℤ (m : quad m) from (integralClosure ℤ _).natCast_mem _).neg)
  refine ⟨(show IsIntegral ℤ (b:quad m) from (integralClosure ℤ _).intCast_mem _).neg.add hi,fun σ => ?_⟩
  have ht := congrArg (fun i => ‖σ i‖) hx
  simp only [map_pow,map_neg,map_natCast,norm_pow,norm_neg,Complex.norm_natCast] at ht
  have hd : ‖σ x‖ ≤ (m:ℝ)+1 := by nlinarith
  have hk' : 2*((m:ℝ)+1) ≤ 2^width n := by exact_mod_cast hk
  unfold y
  rw [map_add,map_neg,map_intCast]
  refine (norm_add_le ..).trans ?_
  rw [norm_neg,Complex.norm_intCast]
  linarith

end
end ZilberPink.Schneider
