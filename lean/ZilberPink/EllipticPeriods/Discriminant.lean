import ZilberPink.HeckeRatio.Parameter
import ZilberPink.EllipticPeriods.Separation
import ZilberPink.AndreModularBranch

namespace ZilberPink.RatioLog

open Precision Precision.LineApprox IntermediateField
open scoped NumberField
noncomputable section

variable {K : IntermediateField ℚ ℂ} [NumberField K] {x y : K} {n m : ℕ}

theorem bounded_root (hx : HeightLE x m) {α : ℂ} {D : ℕ} (hm : 0 < m) (hn : 0 < n)
    (he : α^n = (x:ℂ)) (hd : n * Module.finrank ℚ K ≤ D) :
    Bounded α (2*(m*D)) (2*(m*D)) := by
  obtain ⟨F,hF,_,ha,hD,hh⟩ := Legendre.CM.Node.root_field_height x hn he
  letI := hF
  let a : F := ⟨α,ha⟩
  have ha' : HeightLE a m := by
    apply height_iff.mpr
    have hv : 0 ≤ absoluteHeight a := by unfold absoluteHeight;positivity
    have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    exact (le_mul_of_one_le_left hv h₁).trans (hh.le.trans (height_iff.mp hx))
  exact (bounded_height ha' (hD.trans hd)).mono (by nlinarith) le_rfl

theorem normalized_roots {τ : ℂ} (ht : IsAlgebraic ℚ τ) :
    ∃ M : ℕ, ∀ k β, Bounded β k k → ∀ (a c : ℤ), |a| ≤ 2^k → |c| ≤ 2^k →
      ∀ α : ℂ, α^12 = β/(2*(a-c*τ))^12 → Bounded α (M*k^2) (M*k^2) := by
  obtain ⟨d,l,h⟩ := exists_bounded ht
  refine ⟨2400*d*(l+1),fun k β hβ a c ha hc α hα => ?_⟩
  obtain ⟨F,hF,u,v,hu,hv,hd,⟨K⟩⟩ := h.join hβ
  letI := hF
  have hk : 0 < k := by
    have hp := Module.finrank_pos (R:=ℚ) (M:=F)
    by_contra! he
    rw [show k=0 by omega,mul_zero] at hd
    omega
  let t := (l+1)*k
  have hl : l ≤ t := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hk)
  have hk' : k ≤ t := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hu' := height_scaled (x:=u) ⟨K.a,K.apos,K.a_le,K.first⟩
  have hv' := height_scaled (x:=v) ⟨K.b,K.bpos,K.b_le,K.second⟩
  have ha' := HeightLE.iff_mulHeight.mpr (Sized.int (K:=F) ha).height
  have hc' := HeightLE.iff_mulHeight.mpr (Sized.int (K:=F) hc).height
  have he : HeightLE (2:F) 1 := HeightLE.iff_mulHeight.mpr (Sized.nat (K:=F) (by decide : 2 ≤ 2^1)).height
  let s := v/(2*((a:F)-c*u))^12
  have hs : HeightLE s (100*t) :=
    (height_div hv' ((he.mul (height_sub ha' (hc'.mul hu'))).pow 12)).mono (by omega)
  have hr : α^12 = (s:ℂ) := by
    change α^12 = (v:ℂ)/(2*(a-c*(u:ℂ)))^12
    rwa [hu,hv]
  rw [show 2400*d*(l+1)*k^2 = 2*((100*t)*(12*(d*k))) by unfold t;ring]
  exact bounded_root hs (by omega) (by decide) hr (Nat.mul_le_mul_left _ hd)

end
end ZilberPink.RatioLog

namespace ZilberPink.Schneider.ExpPeriod

open Legendre Legendre.CM RatioLog Coordinates.UpperCharts
noncomputable section

theorem algebraic_quadratic {τ : ℂ} (h : QuadraticSlope τ) : IsAlgebraic ℚ τ := by
  obtain ⟨a,b,he⟩ := h
  have ha : IsAlgebraic ℚ ((a:ℂ)/2) := by simpa using isAlgebraic_algebraMap (A:=ℂ) (a/2)
  have hb : IsAlgebraic ℚ (b:ℂ) := isAlgebraic_algebraMap (A:=ℂ) b
  have hv : IsAlgebraic ℚ (τ-(a:ℂ)/2) := by
    apply IsAlgebraic.of_pow (n:=2) (by decide)
    rw [show (τ-(a:ℂ)/2)^2 = b+((a:ℂ)/2)^2 by linear_combination he]
    exact hb.add (ha.pow 2)
  simpa only [sub_add_cancel] using hv.add ha

theorem factor_gap {τ : ℂ} (hp : 0 < τ.im) (a c : ℤ) (hn : a ≠ 0 ∨ c ≠ 0) :
    min 1 τ.im ≤ ‖(a:ℂ)-c*τ‖ := by
  by_cases hc : c = 0
  · have ha : a ≠ 0 := hn.resolve_right (by simp [hc])
    rw [hc,Int.cast_zero,zero_mul,sub_zero,Complex.norm_intCast]
    exact (min_le_left ..).trans (by exact_mod_cast Int.one_le_abs ha)
  have hi := Complex.abs_im_le_norm ((a:ℂ)-c*τ)
  simp only [Complex.sub_im,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,
    zero_mul,add_zero,zero_sub,abs_neg,abs_mul,abs_of_pos hp] at hi
  have hc' : (1:ℝ) ≤ |(c:ℝ)| := by exact_mod_cast Int.one_le_abs hc
  exact (min_le_right ..).trans ((le_mul_of_one_le_left hp.le hc').trans hi)

open Polynomial in
theorem power_separation {γ y : ℂ} {η : ℝ} {n : ℕ} (hn : 0 < n) (hη : 0 ≤ η)
    (h : ∀ α : ℂ, α^n = y → η ≤ ‖α-γ‖) : η^n ≤ ‖y-γ^n‖ := by
  have prod (S : Multiset ℂ) (he : ∀ α ∈ S, η ≤ ‖α-γ‖) : η^S.card ≤ ‖(S.map (γ-·)).prod‖ := by
    induction S using Multiset.induction_on with
    | empty => simp
    | @cons a S ih =>
      rw [Multiset.card_cons,pow_succ',Multiset.map_cons,Multiset.prod_cons,norm_mul,norm_sub_rev]
      exact mul_le_mul (he _ (by simp)) (ih fun α hα => he α (by simp [hα])) (by positivity) (norm_nonneg _)
  let P : Polynomial ℂ := X^n-C y
  have hm : P.Monic := monic_X_pow_sub_C _ hn.ne'
  have he := prod P.roots (by
    intro α hα
    apply h
    simpa [Polynomial.IsRoot,P,sub_eq_zero] using (mem_roots hm.ne_zero).mp hα)
  have hs := IsAlgClosed.splits P
  rw [←hs.natDegree_eq_card_roots,show P.natDegree = n from natDegree_X_pow_sub_C] at he
  rw [norm_sub_rev,show γ^n-y = P.eval γ by simp [P],hs.eval_eq_prod_roots,hm,one_mul]
  exact he

end
end ZilberPink.Schneider.ExpPeriod

namespace ZilberPink.Schneider.ExpPeriod

open Legendre Legendre.CM RatioLog Coordinates.UpperCharts
noncomputable section

/-- Uniform in the integral linear form, with the complex multiplication period fixed. -/
theorem discriminant_bound {τ : ℂ} (hp : 0 < τ.im) (hj : Delta.J τ+768 ∈ Andre.singular) :
    ∃ C : ℕ, ∀ k β, Bounded β k k → ∀ (a c : ℤ), |a| ≤ 2^k → |c| ≤ 2^k → (a ≠ 0 ∨ c ≠ 0) →
      (b (C*k^432))⁻¹ < ‖β-((a:ℂ)-c*τ)^12 * Node.disc τ‖ := by
  obtain ⟨w,⟨hw,hq⟩,he⟩ := hj
  have hτ := Delta.quadratic_of_J_eq hp hw hq (add_right_cancel he.symm)
  have hJ : IsAlgebraic ℚ (Delta.J τ+768) := by
    have hv : IsIntegral ℚ (Delta.J τ) := (Delta.integral_J hp hτ).tower_top
    exact hv.isAlgebraic.add (by simpa using isAlgebraic_nat (R:=ℚ) (A:=ℂ) 768)
  obtain ⟨γ,C,hγ,hC⟩ := exists_separated_root hp hJ
  obtain ⟨M,hM⟩ := normalized_roots (algebraic_quadratic hτ)
  let δ := min 1 τ.im
  have hδ : 0 < δ := lt_min zero_lt_one hp
  obtain ⟨t,ht⟩ := (power_large (δ^12)⁻¹ 0).exists
  rw [pow_zero,mul_one] at ht
  refine ⟨t+C*M^216*12, fun k β hβ a c ha hc hn => ?_⟩
  have hk : 0 < k := by
    obtain ⟨K,hK,_,_,hd,_⟩ := hβ
    letI := hK
    exact Module.finrank_pos.trans_le hd
  let z := (a:ℂ)-c*τ
  have hz : δ ≤ ‖2*z‖ := by
    refine (factor_gap hp a c hn).trans ?_
    rw [norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
  have hz' : (2*z)^12 ≠ 0 := pow_ne_zero _ (norm_pos_iff.mp (hδ.trans_le hz))
  let p := C*(M*k^2)^216
  have hs : ((b p)⁻¹)^12 ≤ ‖β/(2*z)^12 - γ^12‖ :=
    power_separation (by decide) (inv_nonneg.mpr (b_pos p).le)
      (fun α hα => (hC _ _ (hM k β hβ a c ha hc α hα)).le)
  have hh : (b (t*k^432))⁻¹ < ‖2*z‖^12 := by
    have hv := ht.trans_le (b_mono (Nat.le_mul_of_pos_right t (pow_pos hk 432)))
    exact ((inv_lt_comm₀ (b_pos _) (pow_pos hδ _)).mpr hv).trans_le (pow_le_pow_left₀ hδ.le hz _)
  have he : β-z^12*Node.disc τ = (2*z)^12*(β/(2*z)^12-γ^12) := by
    rw [mul_sub,mul_div_cancel₀ _ hz',←hγ,mul_pow,mul_pow]
    ring
  have hu : (t+C*M^216*12)*k^432 = t*k^432+p*12 := by
    unfold p
    rw [add_mul,mul_pow,←pow_mul,show 2*216=432 by decide]
    ring
  change _ < ‖β-z^12*Node.disc τ‖
  rw [hu,b_add,b_mul p 12,mul_inv,←inv_pow,he,norm_mul,norm_pow]
  exact (mul_lt_mul_of_pos_right hh (pow_pos (inv_pos.mpr (b_pos p)) 12)).trans_le
    (mul_le_mul_of_nonneg_left hs (by positivity))

end
end ZilberPink.Schneider.ExpPeriod
