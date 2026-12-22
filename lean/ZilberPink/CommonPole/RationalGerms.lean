import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import ZilberPink.NodeHeckeEisenstein
import ZilberPink.NodeHeckeInvariant

/-! Rational Taylor coefficients of the inverse nome at the cusp. -/

namespace ZilberPink.Legendre.CM.Node

open Filter
open scoped Topology
noncomputable section

def κ : ℂ := 2*Real.pi*Complex.I

theorem κ_ne : κ ≠ 0 := by simp [κ,Real.pi_ne_zero]

theorem q_exp (z : ℂ) : q z = Complex.exp (κ*z) := by
  rw [q,Delta.nome,←Complex.exp_nat_mul,κ]
  congr 1
  push_cast
  ring

end
end ZilberPink.Legendre.CM.Node

/-!
# Rational analytic germs

Taylor coefficients use the factorial normalization. The order-by-order
argument for composition also applies to the implicit equation g(t)=t f(g(t)).
-/

namespace ZilberPink.Legendre.CM.Node

open FrameTaylor Filter
open scoped Topology
noncomputable section

def rationalField : Subfield ℂ := (algebraMap ℚ ℂ).fieldRange

structure RationalGerm (f : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ f 0
  coeff : ∀ k, scaled 1 f k ∈ rationalField

namespace RationalGerm
variable {f g : ℂ → ℂ}

theorem value (h : RationalGerm f) : f 0 ∈ rationalField := by simpa using h.coeff 0

theorem of_rat (h : AnalyticAt ℂ f 0) (hq : ∀ k, ∃ n : ℚ, scaled 1 f k = (n:ℂ)) :
    RationalGerm f :=
  ⟨h,fun k => let ⟨n,hn⟩ := hq k; ⟨n,hn.symm⟩⟩

theorem exists_rat (h : RationalGerm f) (k) : ∃ n : ℚ, scaled 1 f k = (n:ℂ) := by
  obtain ⟨n,hn⟩ := h.coeff k
  exact ⟨n,hn.symm⟩

theorem congr (h : RationalGerm f) (he : f =ᶠ[𝓝 0] g) : RationalGerm g :=
  ⟨h.analytic.congr he,fun k => scaled_congr 1 he k ▸ h.coeff k⟩

theorem const {a : ℂ} (ha : a ∈ rationalField) : RationalGerm (fun _ => a) := by
  refine ⟨analyticAt_const,fun k => ?_⟩
  rw [scaled_const]
  split
  · exact ha
  exact rationalField.zero_mem

theorem var : RationalGerm id := by
  refine ⟨analyticAt_id,fun k => ?_⟩
  unfold scaled OrbitDescent.Jet.coeff
  rw [iteratedDeriv_id]
  by_cases h : k = 1 <;> simp [h]

theorem tail (h : RationalGerm f) : RationalGerm (dslope f 0) :=
  ⟨analytic_dslope h.analytic,fun k => (coeff_dslope h.analytic k).symm ▸ h.coeff (k+1)⟩

theorem add (h : RationalGerm f) (j : RationalGerm g) : RationalGerm (fun t => f t+g t) :=
  ⟨h.analytic.add j.analytic,fun k => (scaled_add 1 h.analytic j.analytic k).symm ▸
    rationalField.add_mem (h.coeff k) (j.coeff k)⟩

theorem mul (h : RationalGerm f) (j : RationalGerm g) : RationalGerm (fun t => f t*g t) := by
  refine ⟨h.analytic.mul j.analytic,fun k => ?_⟩
  rw [scaled_mul 1 h.analytic j.analytic]
  exact rationalField.sum_mem fun i _ => rationalField.mul_mem (h.coeff i) (j.coeff _)

theorem sub (h : RationalGerm f) (j : RationalGerm g) : RationalGerm (fun t => f t-g t) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add ((const (rationalField.neg_mem rationalField.one_mem)).mul j)

theorem pow (h : RationalGerm f) (k : ℕ) : RationalGerm (fun t => f t^k) := by
  induction k with
  | zero => simpa using const rationalField.one_mem
  | succ k ih => simpa only [pow_succ] using ih.mul h

private theorem mul_tail {k : ℕ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (h₀ : f 0 = 0)
    (h : ∀ i ≤ k, scaled 1 f i ∈ rationalField) (j : ∀ i < k, scaled 1 g i ∈ rationalField) :
    scaled 1 (fun z => f z*g z) k ∈ rationalField := by
  rw [scaled_mul 1 hf hg]
  refine rationalField.sum_mem fun i hi => ?_
  rw [Finset.mem_range] at hi
  rcases i with _ | i
  · simp [h₀]
  exact rationalField.mul_mem (h _ (by omega)) (j _ (by omega))

theorem inv (h : RationalGerm f) (hn : f 0 ≠ 0) : RationalGerm (fun t => (f t)⁻¹) := by
  let v := fun t => (f t)⁻¹
  let u := fun t => f 0-f t
  have hu : RationalGerm u := (const h.value).sub h
  have hv : AnalyticAt ℂ v 0 := h.analytic.inv hn
  have he : v =ᶠ[𝓝 0] fun t => (f 0)⁻¹*(1+u t*v t) := by
    filter_upwards [h.analytic.continuousAt.eventually_ne hn] with t ht
    unfold u v
    field_simp
    ring
  refine ⟨hv,fun k => ?_⟩
  change scaled 1 v k ∈ rationalField
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [scaled_congr 1 he,scaled_const_mul,scaled_add 1 analyticAt_const (hu.analytic.fun_mul hv)]
    exact rationalField.mul_mem (rationalField.inv_mem h.value)
      (rationalField.add_mem ((const rationalField.one_mem).coeff k)
        (mul_tail hu.analytic hv (sub_self _) (fun i _ => hu.coeff i) ih))

theorem div (h : RationalGerm f) (j : RationalGerm g) (hn : g 0 ≠ 0) :
    RationalGerm (fun t => f t/g t) := by simpa only [div_eq_mul_inv] using h.mul (j.inv hn)

private theorem comp_coeff (hg : AnalyticAt ℂ g 0) (hg₀ : g 0 = 0) (k : ℕ)
    (hj : ∀ i ≤ k, scaled 1 g i ∈ rationalField) (h : RationalGerm f) :
    scaled 1 (fun t => f (g t)) k ∈ rationalField := by
  induction k using Nat.strong_induction_on generalizing f with
  | h k ih =>
    let u := fun t => dslope f 0 (g t)
    have hu : AnalyticAt ℂ u 0 := h.tail.analytic.comp_of_eq hg hg₀
    have he : (fun t => f (g t)) = fun t => f 0 + g t*u t := by
      funext t
      have h' := sub_smul_dslope f 0 (g t)
      simp only [sub_zero,smul_eq_mul] at h'
      unfold u
      rw [h']
      ring
    rw [he,scaled_add 1 analyticAt_const (hg.fun_mul hu)]
    exact rationalField.add_mem ((const h.value).coeff k)
      (mul_tail hg hu hg₀ hj (fun i hi => ih i hi (fun m hm => hj m (hm.trans hi.le)) h.tail))

theorem comp (h : RationalGerm f) (j : RationalGerm g) (hg₀ : g 0 = 0) :
    RationalGerm (fun t => f (g t)) :=
  ⟨h.analytic.comp_of_eq j.analytic hg₀,fun k => comp_coeff j.analytic hg₀ k (fun i _ => j.coeff i) h⟩

theorem implicit_eq (h : RationalGerm f) (hg : AnalyticAt ℂ g 0) (hg₀ : g 0 = 0)
    (he : g =ᶠ[𝓝 0] fun t => t*f (g t)) : RationalGerm g := by
  refine ⟨hg,fun k => ?_⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [scaled_congr 1 he]
    exact mul_tail analyticAt_id (h.analytic.comp_of_eq hg hg₀) rfl (fun i _ => var.coeff i)
      (fun i hi => comp_coeff hg hg₀ i (fun m hm => ih m (hm.trans_lt hi)) h)

private theorem diff_coeff (f : ℂ → ℂ) (k : ℕ) :
    scaled 1 (deriv f) k = (k+1:ℕ)*scaled 1 f (k+1) := by
  unfold scaled OrbitDescent.Jet.coeff
  rw [iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul,one_pow,one_pow,one_mul,one_mul]
  have hn : (↑(k+1):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp

theorem derivative (h : RationalGerm f) : RationalGerm (deriv f) := by
  refine ⟨h.analytic.deriv, fun k => ?_⟩
  rw [diff_coeff]
  exact rationalField.mul_mem (natCast_mem _ _) (h.coeff (k+1))

theorem log (h : RationalGerm f) (hf : f 0 = 1) :
    RationalGerm (fun t => Complex.log (f t)) := by
  let g := fun t => Complex.log (f t)
  have h₀ : f 0 ∈ Complex.slitPlane := by simp [hf]
  have hg : RationalGerm (deriv g) := by
    apply (h.derivative.div h (by simp [hf])).congr
    filter_upwards [h.analytic.eventually_analyticAt,
      h.analytic.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds h₀)] with t ht hp
    exact (ht.differentiableAt.hasDerivAt.clog hp).deriv.symm
  refine ⟨h.analytic.clog h₀,fun k => ?_⟩
  rcases k with _ | k
  · simp [hf]
  have hn : (↑(k+1):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have he : scaled 1 g (k+1) = scaled 1 (deriv g) k / (k+1:ℕ) := by
    rw [diff_coeff,mul_div_cancel_left₀ _ hn]
  rw [he]
  exact rationalField.div_mem (hg.coeff k) (natCast_mem _ _)

theorem polynomial (P : Polynomial ℤ) : RationalGerm (fun t : ℂ => Polynomial.aeval t P) := by
  induction P using Polynomial.induction_on' with
  | add p q h g => simpa only [map_add] using h.add g
  | monomial n c =>
    simp only [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,Polynomial.aeval_C,map_pow,Polynomial.aeval_X]
    exact (const (intCast_mem _ _)).mul (var.pow n)

end RationalGerm
end
end ZilberPink.Legendre.CM.Node

/-! Rational Taylor coefficients of the two level-one Eisenstein
series and the normalized discriminant at the cusp. -/

namespace ZilberPink.Legendre.CM.Node

open FrameTaylor UpperHalfPlane ModularForm EisensteinSeries
noncomputable section

def eisen4Q := cuspFunction 1 E₄

theorem eisen4Q_analytic : AnalyticAt ℂ eisen4Q 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL

theorem eisen4Q_zero : eisen4Q 0 = 1 := by
  have h := E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2,rfl⟩
  simpa [qExpansion_coeff,eisen4Q] using h

theorem discQ_eq : discQ = fun u => (eisen4Q u ^ 3 - eisenQ u ^ 2) / 1728 := by
  funext u
  by_cases h : u = 0
  · simp [h,discQ_zero,eisen4Q_zero,eisenQ_zero]
  simp only [discQ,eisen4Q,eisenQ,UpperHalfPlane.cuspFunction,
    Function.Periodic.cuspFunction_eq_of_nonzero _ _ h,Function.comp_apply]
  exact discriminant_eq_E₄_cube_sub_E₆_sq _

theorem eisenQ_rational (m : ℕ) : ∃ r : ℚ, scaled 1 eisenQ m = (r:ℂ) := by
  by_cases hm : m = 0
  · exact ⟨1,by simp [hm,eisenQ_zero]⟩
  obtain ⟨k,hk⟩ := eisen_coefficient hm
  exact ⟨-504*k,by simpa using hk⟩

theorem eisen4Q_rational (m : ℕ) : ∃ r : ℚ, scaled 1 eisen4Q m = (r:ℂ) := by
  by_cases hm : m = 0
  · exact ⟨1,by simp [hm,eisen4Q_zero]⟩
  have he := E_qExpansion_coeff (k:=4) (by norm_num) ⟨2,rfl⟩ m
  rw [if_neg hm,show bernoulli 4 = -1 / 30 by decide +kernel] at he
  have h : scaled 1 eisen4Q m = (qExpansion 1 E₄).coeff m := by
    simp [scaled,OrbitDescent.Jet.coeff,eisen4Q,qExpansion_coeff,div_eq_mul_inv,mul_comm]
  change (qExpansion 1 E₄).coeff m = _ at he
  obtain ⟨k,hk⟩ : ∃ k : ℕ, scaled 1 eisen4Q m = 240 * (k : ℂ) := by
    rw [h,he]
    norm_num
  exact ⟨240*k,by simpa using hk⟩

theorem rational_unit : RationalGerm unit := by
  have h4 := RationalGerm.of_rat eisen4Q_analytic eisen4Q_rational
  have h6 := RationalGerm.of_rat eisenQ_analytic eisenQ_rational
  have hd : RationalGerm discQ := by
    rw [discQ_eq]
    exact ((h4.pow 3).sub (h6.pow 2)).div
      (RationalGerm.const (by exact_mod_cast (natCast_mem rationalField 1728))) (by norm_num)
  exact hd.tail

end
end ZilberPink.Legendre.CM.Node

/-! The analytic inverse of the reciprocal modular invariant has rational Taylor coefficients. -/

namespace ZilberPink.Legendre.CM.Node

open Filter
open scoped Topology
noncomputable section

theorem rational_cusp :
    ∃ u : ℂ → ℂ, RationalGerm u ∧ u 0 = 1 ∧
      ∀ᶠ s in 𝓝 0, ∀ z : ℂ, 0 < z.im → q z = s*u s → Delta.J z + 768 = s⁻¹ := by
  let v := fun t : ℂ => eisenQ t^2 / unit t + 1728*t
  have hj := RationalGerm.of_rat eisenQ_analytic eisenQ_rational
  have ht := rational_unit
  have hr : RationalGerm v := ((hj.pow 2).div ht (by simp [unit_zero])).add
    ((RationalGerm.const (by exact_mod_cast (natCast_mem rationalField 1728))).mul RationalGerm.var)
  have hv := hr.analytic
  have hv' : v 0 = 1 := by simp [v,unit_zero,eisenQ_zero]
  have hJ (z : ℂ) (hz : 0 < z.im) : Delta.J z + 768 = v (q z)/q z := by
    have h := ratio_eq hz
    rw [ratio,eisen_eq hz,disc_eq hz] at h
    unfold v
    rw [add_div,div_div,mul_comm (unit _),mul_div_cancel_right₀ _ (q_ne z),h]
    ring
  let f := fun t => t / v t
  have hf : AnalyticAt ℂ f 0 := analyticAt_id.div hv (by simp [hv'])
  have hd : deriv f 0 ≠ 0 := by
    have h := ((hasDerivAt_id (0:ℂ)).div hv.differentiableAt.hasDerivAt (by simp [hv'])).deriv
    have he : deriv f 0 = 1 := by simpa [hv'] using h
    rw [he]
    exact one_ne_zero
  obtain ⟨g,hg,hg₀,h⟩ : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ ∀ᶠ s in 𝓝 0, f (g s) = s := by
    have h₀ : f 0 = 0 := zero_div _
    rw [←h₀]
    exact ⟨_,hf.analyticAt_localInverse hd,(hf.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds.trans h₀.symm,
      hf.hasStrictDerivAt.eventually_right_inverse hd⟩
  let u := v ∘ g
  have hu : AnalyticAt ℂ u 0 := hv.comp_of_eq hg hg₀
  have hu₀ : u 0 = 1 := by simp [u,hg₀,hv']
  have he : g =ᶠ[𝓝 0] fun s => s*v (g s) := by
    filter_upwards [h,hu.continuousAt.eventually_ne (show u 0 ≠ 0 by simp [hu₀])] with s hs hn
    exact (div_eq_iff hn).mp hs
  refine ⟨u,hr.comp (hr.implicit_eq hg hg₀ he) hg₀,hu₀,?_⟩
  filter_upwards [h,hu.continuousAt.eventually_ne (show u 0 ≠ 0 by rw [hu₀];exact one_ne_zero)] with s hs hu'
  intro z hz hq
  have he : g s = s*u s := (div_eq_iff hu').mp hs
  rw [hJ z hz,hq,←he,←inv_div,show g s / v (g s) = s from hs]

end
end ZilberPink.Legendre.CM.Node

namespace ZilberPink.IncidenceCount

open Filter Legendre Legendre.CM Legendre.CM.Node
open scoped Topology
noncomputable section

theorem lift_cusp {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hu₀ : u 0 = 1)
    {P : ℂ → Prop} (h : ∀ᶠ t in 𝓝 0, P t) :
    ∀ᶠ z in cusp, ∃ s : ℂ, q z = s*u s ∧ P s := by
  let f := fun t => t*u t
  have hf : AnalyticAt ℂ f 0 := analyticAt_id.mul hu
  have h₀ : f 0 = 0 := zero_mul _
  have hd : deriv f 0 ≠ 0 := by
    have h' := ((hasDerivAt_id (0:ℂ)).mul hu.differentiableAt.hasDerivAt).deriv
    have e : deriv f 0 = 1 := by simpa [hu₀] using h'
    rw [e];exact one_ne_zero
  obtain ⟨g,hg,hg₀,he⟩ : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ ∀ᶠ s in 𝓝 0, f (g s) = s := by
    rw [←h₀]
    exact ⟨_,hf.analyticAt_localInverse hd,(hf.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds.trans h₀.symm,
      hf.hasStrictDerivAt.eventually_right_inverse hd⟩
  have ht : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [hg₀] using hg.continuousAt.tendsto
  filter_upwards [q_limit.eventually he,(ht.comp q_limit).eventually h] with z he hh
  exact ⟨g (q z),he.symm,hh⟩

end
end ZilberPink.IncidenceCount
