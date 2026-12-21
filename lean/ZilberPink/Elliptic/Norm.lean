import ZilberPink.ComplexRational
import ZilberPink.Elliptic.CoefficientSize
import ZilberPink.LineApproxEmbeddings
import ZilberPink.LineApproxSize

/-!
# The integral norm of a polynomial over a number field

The product over all complex embeddings has integer coefficients
when the original coefficients are integral. One small factor
controls the value of the product at a prescribed argument.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial NumberField
open scoped NumberField
noncomputable section

variable {K : Type} [Field K] [NumberField K]

private theorem integer_of_fixed {x : ℂ} (hi : IsIntegral ℤ x) (h : ∀ σ : ℂ ≃+* ℂ, σ x = x) :
    ∃ n : ℤ, (n:ℂ) = x := by
  obtain ⟨r,rfl⟩ := rational_of_fixed h
  have hr : IsIntegral ℤ r := (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp hi
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hr
  exact ⟨n,by rw [←hn]; simp⟩

/-- The complex norm polynomial lifts to an integer polynomial of the expected degree. -/
theorem exists_norm_polynomial {P : Polynomial K} (hp : P ≠ 0)
    (hi : ∀ i, IsIntegral ℤ (P.coeff i)) :
    ∃ q : Polynomial ℤ, q ≠ 0 ∧ poly q = ∏ σ : K →+* ℂ, P.map σ ∧
      q.natDegree = Module.finrank ℚ K * P.natDegree := by
  classical
  let T := ∏ σ : K →+* ℂ, P.map σ
  have hmap (σ : K →+* ℂ) : P.map σ ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).mpr hp
  have hn : T ≠ 0 := Finset.prod_ne_zero_iff.mpr fun σ _ => hmap σ
  have hd : T.natDegree = Module.finrank ℚ K * P.natDegree := by
    rw [show T = ∏ σ : K →+* ℂ, P.map σ from rfl,natDegree_prod _ _ (fun σ _ => hmap σ)]
    simp only [natDegree_map,Finset.sum_const,Finset.card_univ,Embeddings.card,nsmul_eq_mul,Nat.cast_id]
  have he (τ : ℂ ≃+* ℂ) : T.map τ.toRingHom = T := by
    let π : Equiv.Perm (K →+* ℂ) := {
      toFun := fun σ => τ.toRingHom.comp σ
      invFun := fun σ => τ.symm.toRingHom.comp σ
      left_inv := fun _ => RingHom.ext fun _ => τ.symm_apply_apply _
      right_inv := fun _ => RingHom.ext fun _ => τ.apply_symm_apply _ }
    simp only [T,Polynomial.map_prod,Polynomial.map_map]
    exact Equiv.prod_comp π (fun σ => P.map σ)
  let R := integralClosure ℤ ℂ
  have hT : T ∈ lifts (algebraMap R ℂ) := by
    apply Subsemiring.prod_mem
    intro σ _
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    rw [coeff_map]
    exact ⟨⟨_,(hi i).map σ.toIntAlgHom⟩,rfl⟩
  have hc : T ∈ lifts (Int.castRingHom ℂ) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    obtain ⟨v,hv⟩ := (lifts_iff_coeff_lifts T).mp hT i
    have hvi : IsIntegral ℤ (T.coeff i) := hv ▸ v.prop
    exact integer_of_fixed hvi fun τ => (coeff_map τ.toRingHom i).symm.trans
      (congrArg (fun Q : Polynomial ℂ => Q.coeff i) (he τ))
  obtain ⟨q,hq⟩ := (mem_lifts T).mp hc
  have hq' : poly q = T := hq
  refine ⟨q,?_,hq',?_⟩
  · exact fun h => hn (by simp [←hq',h,poly])
  rw [←degree_poly q,hq',hd]

variable {P : Polynomial K} {q : Polynomial ℤ} {H : ℕ} {B : ℝ}

omit [NumberField K] in
private theorem sum_bound (hc : ∀ (σ : K →+* ℂ) i, ‖σ (P.coeff i)‖ ≤ Real.exp B)
    (σ : K →+* ℂ) :
    ∑ i ∈ Finset.range (H+1), ‖(P.map σ).coeff i‖ ≤ Real.exp (H+B) := by
  calc
    _ ≤ ∑ _ ∈ Finset.range (H+1), Real.exp B :=
      Finset.sum_le_sum fun i _ => by rw [coeff_map]; exact hc σ i
    _ = ((H:ℝ)+1) * Real.exp B := by simp
    _ ≤ Real.exp (H+B) := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le

theorem norm_polynomial_size (hq : q ≠ 0) (he : poly q = ∏ σ : K →+* ℂ, P.map σ)
    (hd : P.natDegree ≤ H) (hc : ∀ (σ : K →+* ℂ) i, ‖σ (P.coeff i)‖ ≤ Real.exp B) :
    size q ≤ Module.finrank ℚ K * (2*(H:ℝ)+B) := by
  classical
  have hdeg : q.natDegree ≤ Module.finrank ℚ K * H := by
    rw [←degree_poly q,he]
    calc
      _ ≤ ∑ σ : K →+* ℂ, (P.map σ).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _ : K →+* ℂ, H := Finset.sum_le_sum fun σ _ => natDegree_map_le.trans hd
      _ = _ := by simp [Embeddings.card]
  have hm (σ : K →+* ℂ) : (P.map σ).mahlerMeasure ≤ Real.exp (H+B) := calc
    _ ≤ (P.map σ).sum (fun _ x => ‖x‖) := mahlerMeasure_le_sum_norm_coeff _
    _ = ∑ i ∈ Finset.range (H+1), ‖(P.map σ).coeff i‖ :=
      sum_over_range' _ (by simp) _ (Nat.lt_succ_of_le (natDegree_map_le.trans hd))
    _ ≤ _ := sum_bound hc σ
  have hp : (poly q).mahlerMeasure ≤ Real.exp (Module.finrank ℚ K * (H+B)) := calc
    _ = ∏ σ : K →+* ℂ, (P.map σ).mahlerMeasure := by
      rw [he]
      simp only [Finset.prod,prod_mahlerMeasure_eq_mahlerMeasure_prod,Multiset.map_map,Function.comp_def]
    _ ≤ ∏ _ : K →+* ℂ, Real.exp (H+B) :=
      Finset.prod_le_prod (fun σ _ => mahlerMeasure_nonneg _) (fun σ _ => hm σ)
    _ = _ := by rw [Finset.prod_const,Finset.card_univ,Embeddings.card,Real.exp_nat_mul]
  have ht := Real.log_le_log (mahlerMeasure_pos_of_ne_zero (poly_ne hq)) hp
  rw [Real.log_exp] at ht
  rw [size,logMahlerMeasure_eq_log_MahlerMeasure]
  have hd' : (q.natDegree:ℝ) ≤ Module.finrank ℚ K * (H:ℝ) := by exact_mod_cast hdeg
  linarith only [hd',ht]

omit [NumberField K] in
private theorem eval_bound (hd : P.natDegree ≤ H)
    (hc : ∀ (σ : K →+* ℂ) i, ‖σ (P.coeff i)‖ ≤ Real.exp B) (σ : K →+* ℂ) (z : ℂ) :
    ‖(P.map σ).eval z‖ ≤ Real.exp (H+B+H*Real.posLog ‖z‖) := by
  have hz : ‖z‖ ≤ Real.exp (Real.posLog ‖z‖) := by
    rcases eq_or_ne z 0 with rfl | hn
    · rw [norm_zero]
      exact (Real.exp_pos _).le
    exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr hn)).mp (le_max_right _ _)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_map_le.trans hd))]
  calc
    _ ≤ ∑ i ∈ Finset.range (H+1), ‖(P.map σ).coeff i * z^i‖ := norm_sum_le ..
    _ ≤ ∑ i ∈ Finset.range (H+1), ‖(P.map σ).coeff i‖ * Real.exp (H*Real.posLog ‖z‖) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_mul,norm_pow,Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hz i).trans
        (pow_le_pow_right₀ (Real.one_le_exp_iff.mpr (le_max_left ..))
          (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))) (norm_nonneg _)
    _ ≤ _ := by
      rw [←Finset.sum_mul,Real.exp_add]
      exact mul_le_mul_of_nonneg_right (sum_bound hc σ) (Real.exp_pos _).le

/-- Retain the value at one embedding when bounding the product. -/
theorem norm_polynomial_eval (he : poly q = ∏ σ : K →+* ℂ, P.map σ)
    (hd : P.natDegree ≤ H) (hB : 0 ≤ B) (hc : ∀ (σ : K →+* ℂ) i, ‖σ (P.coeff i)‖ ≤ Real.exp B)
    (σ : K →+* ℂ) (z : ℂ) :
    ‖(poly q).eval z‖ ≤ ‖P.eval₂ σ z‖ * Real.exp (Module.finrank ℚ K * (H+B+H*Real.posLog ‖z‖)) := by
  classical
  let S := Finset.univ.erase σ
  let L := (H:ℝ)+B+H*Real.posLog ‖z‖
  have hL : 0 ≤ L := add_nonneg (add_nonneg (Nat.cast_nonneg _) hB) (mul_nonneg (Nat.cast_nonneg _) (le_max_left ..))
  have hS : S.card ≤ Module.finrank ℚ K := by
    rw [←Embeddings.card K ℂ]
    exact Finset.card_le_univ _
  rw [he,eval_prod,norm_prod,←Finset.mul_prod_erase _ _ (Finset.mem_univ σ),eval_map]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∏ τ ∈ S, Real.exp L :=
      Finset.prod_le_prod (fun τ _ => norm_nonneg _) (fun τ _ => eval_bound hd hc τ z)
    _ = Real.exp (S.card * L) := by rw [Finset.prod_const,Real.exp_nat_mul]
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) hL)

end
end ZilberPink.Precision.LineApprox

/-!
## An integer norm for a nonzero slope coefficient

One embedding retains the small analytic value. The common
denominator, the dilation and all other embeddings are charged
to the same bound, linear in the derivative order.
-/

namespace ZilberPink.Schneider.Curve.RayInput

open Polynomial RatioLog Precision
noncomputable section

variable {L H b : ℕ}

theorem jetBudget_le (hb : 512 ≤ b) (hH : L+1 ≤ H) : jetBudget L H b + 3 ≤ H*b^2 := by
  have h : 1 ≤ H*b := Nat.mul_pos (by omega) (by omega)
  calc
    _ ≤ 40*(2*H)*(2*b) + 3*(H*b) := by
      unfold jetBudget
      exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 40 (by omega)) (by omega)) (by omega)
    _ = H*b*163 := by ring
    _ ≤ H*b*b := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

private theorem two_pow_bound (n : ℕ) : (2:ℝ)^n ≤ Real.exp n := by
  rw [show (n:ℝ) = (n:ℝ)*1 by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) n

private theorem total_cost {B h d : ℝ} (hb : 512 ≤ B) (hh : 0 ≤ h) (hd : d ≤ B) :
    h*B^2 + h*B + d*(2*h+3*h*B^2+h*B) ≤ B^4*h := by
  have hp : 0 ≤ B := by linarith
  have h₁ := mul_le_mul_of_nonneg_left (show 1 ≤ B^2 by nlinarith) hh
  have h₂ := mul_le_mul_of_nonneg_left (show B ≤ B^2 by nlinarith) hh
  calc
    _ ≤ 2*h*B^2 + B*(6*h*B^2) := by
      exact add_le_add (by linarith only [h₂])
        (mul_le_mul hd (by linarith only [h₁,h₂]) (by positivity) hp)
    _ = (2+6*B)*(h*B^2) := by ring
    _ ≤ B^2*(h*B^2) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := by ring

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}
    {D E : Curve} {u v α β : ℂ} {a : ℕ} {T : RayInput K}

/-- The cost is linear in the coefficient order. No upper bound
on that order is needed. -/
theorem Realizes.norm_jet (h : T.Realizes σ D E u v α β)
    (hu : u ∉ D.L.lattice) (hv : v ∉ E.L.lattice) (ha : T.Cleared a b)
    (hb : 512 ≤ b) (hd : Module.finrank ℚ K ≤ b) (hH : L+1 ≤ H) (hn : L+2*H+6 ≤ 2^b)
    {c : Table L} (hc : ∀ i j k, |c i j k| ≤ 2^(H*b^2)) (hw : Real.posLog ‖D.w‖ ≤ (b:ℝ))
    (hp : T.poly c H ≠ 0) :
    ∃ q : Polynomial ℤ, q ≠ 0 ∧ LineApprox.size q ≤ (b:ℝ)^4 * H ∧
      ∀ s : ℂ, ‖s‖ ≤ (b:ℝ) → ‖(LineApprox.poly q).eval s‖ ≤
        ‖CauchyJet.coefficient (D.ray E c u v α β s) H‖ * Real.exp ((b:ℝ)^4 * H) := by
  classical
  let d := denominator a L H ^ 3
  have hpos : 0 < d := pow_pos (denominator_pos ha.pos L H) _
  have hj := jetBudget_le hb hH
  have hsize : 3*b+H*b^2+jetBudget L H b ≤ 3*H*b^2 := by
    have h₁ : 3*b ≤ H*b^2 :=
      (show 3*b ≤ b^2 by nlinarith).trans (le_mul_of_one_le_left (Nat.zero_le _) (by omega))
    rw [mul_assoc 3 H]
    omega
  let P := C (d:K) * T.poly c H
  have hP : P ≠ 0 := mul_ne_zero (C_ne_zero.mpr (Nat.cast_ne_zero.mpr hpos.ne')) hp
  have hdeg : P.natDegree ≤ H := (natDegree_C_mul_le _ _).trans (T.poly_degree c H)
  have hcoeff (i : ℕ) : Sized (P.coeff i) (3*H*b^2) := by
    unfold P
    rw [coeff_C_mul]
    exact (h.poly_bound hu hv ha hn hc le_rfl i).mono hsize
  have hbound (τ : K →+* ℂ) (i : ℕ) : ‖τ (P.coeff i)‖ ≤ Real.exp (3*(H:ℝ)*(b:ℝ)^2) := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      ((hcoeff i).bound τ).trans (two_pow_bound _)
  obtain ⟨q,hq,he,_⟩ := LineApprox.exists_norm_polynomial hP (fun i => (hcoeff i).integral)
  have ht := total_cost (show (512:ℝ) ≤ b by exact_mod_cast hb) (Nat.cast_nonneg (α:=ℝ) H)
    (show (Module.finrank ℚ K:ℝ) ≤ b by exact_mod_cast hd)
  have hnon : 0 ≤ (H:ℝ)*(b:ℝ)^2 + H*b := by positivity
  refine ⟨q,hq,?_,fun s hs => ?_⟩
  · have hi := LineApprox.norm_polynomial_size hq he hdeg hbound
    have h' : 0 ≤ (Module.finrank ℚ K:ℝ) * ((H:ℝ)*b) := by positivity
    linarith only [ht,hi,h',hnon]
  have hlog : Real.posLog ‖s‖ ≤ (b:ℝ) := by
    apply max_le (Nat.cast_nonneg _)
    rcases eq_or_ne s 0 with rfl | h'
    · simp
    linarith only [hs,Real.log_le_sub_one_of_pos (norm_pos_iff.mpr h')]
  have hden : (d:ℝ) ≤ Real.exp ((H:ℝ)*(b:ℝ)^2) := by
    have h' : d ≤ 2^(H*b^2) := (denominator_cube_bound ha.small hn).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    have h'' : (d:ℝ) ≤ (2:ℝ)^(H*b^2) := by exact_mod_cast h'
    simpa only [Nat.cast_mul,Nat.cast_pow] using h''.trans (two_pow_bound _)
  have hw' : ‖D.w‖^H ≤ Real.exp ((H:ℝ)*(b:ℝ)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) ((Real.log_le_iff_le_exp (norm_pos_iff.mpr D.hw)).mp
      ((le_max_right ..).trans hw)) _
  let v₀ := ‖CauchyJet.coefficient (D.ray E c u v α β s) H‖
  have hv₀ : 0 ≤ v₀ := norm_nonneg _
  have h₀ : ‖P.eval₂ σ s‖ ≤ v₀ * Real.exp ((H:ℝ)*(b:ℝ)^2 + H*b) := by
    unfold P
    rw [eval₂_mul,eval₂_C,map_natCast,h.poly_eval hu hv,norm_mul,Complex.norm_natCast,norm_mul,norm_pow,Real.exp_add]
    change (d:ℝ)*(‖D.w‖^H*v₀) ≤ _
    rw [←mul_assoc,mul_comm _ v₀]
    gcongr
  let R := (Module.finrank ℚ K:ℝ) * ((H:ℝ)+3*H*(b:ℝ)^2+H*Real.posLog ‖s‖)
  have hR : (H:ℝ)*(b:ℝ)^2 + H*b + R ≤ (b:ℝ)^4*H := by
    refine le_trans ?_ ht
    unfold R
    gcongr
    linarith only [Nat.cast_nonneg (α:=ℝ) H]
  calc
    _ ≤ ‖P.eval₂ σ s‖ * Real.exp R := LineApprox.norm_polynomial_eval he hdeg (by positivity) hbound σ s
    _ ≤ (v₀ * Real.exp ((H:ℝ)*(b:ℝ)^2+H*b)) * Real.exp R := mul_le_mul_of_nonneg_right h₀ (by positivity)
    _ ≤ _ := by rw [mul_assoc,←Real.exp_add]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hR) hv₀

end
end ZilberPink.Schneider.Curve.RayInput
