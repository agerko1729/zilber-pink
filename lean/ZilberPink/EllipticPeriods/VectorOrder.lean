import ZilberPink.EllipticPeriods.Perturbation
import ZilberPink.EllipticPeriods.VectorJets

/-!
# Specialization of the trivariate auxiliary polynomial

If the second coordinate at the center kills the entire polynomial,
divide out its linear factor. Each division consumes one degree,
and costs only one order on every nonhorizontal ray. A bound for
the residual polynomial comes from the exponential and the first
elliptic coordinate. Continuity in the slope moves that bound
off the horizontal ray.
-/

namespace ZilberPink.Schneider.ExpPeriod.Vector

open Set Filter Polynomial Legendre.AtInfinity Legendre.CuspBalance
open scoped Topology
noncomputable section

private structure Family (f : ℂ → ℂ → ℂ) : Prop where
  analytic : ∀ s, AnalyticAt ℂ (f s) 0
  jet : ∀ n, Continuous (fun s => iteratedDeriv n (f s) 0)

private theorem Family.dilate {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) {a : ℂ → ℂ}
    (ha : Continuous a) : Family (fun s t => f (a s*t)) := by
  refine ⟨fun s => h.comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero _),fun n => ?_⟩
  have he (s : ℂ) : iteratedDeriv n (fun t => f (a s*t)) 0 = (a s)^n*iteratedDeriv n f 0 := by
    have ht := Germ.coefficient_dilate h (a s) n
    rw [CauchyJet.coefficient,CauchyJet.coefficient,smul_eq_mul,smul_eq_mul,mul_left_comm (a s ^ n)] at ht
    exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))) ht
  simp_rw [he]
  exact (ha.pow n).mul continuous_const

private theorem Family.mul {f g : ℂ → ℂ → ℂ} (hf : Family f) (hg : Family g) :
    Family (fun s t => f s t*g s t) := by
  refine ⟨fun s => (hf.analytic s).mul (hg.analytic s),fun n => ?_⟩
  have he (s : ℂ) := iteratedDeriv_fun_mul (n:=n) (hf.analytic s).contDiffAt (hg.analytic s).contDiffAt
  simp_rw [he]
  exact continuous_finsetSum _ fun i _ => (continuous_const.mul (hf.jet i)).mul (hg.jet (n-i))

private theorem Family.sum {I : Type} [Fintype I] {f : I → ℂ → ℂ → ℂ} (hf : ∀ i, Family (f i)) :
    Family (fun s t => ∑ i, f i s t) := by
  refine ⟨fun s => Finset.analyticAt_fun_sum _ fun i _ => (hf i).analytic s,fun n => ?_⟩
  have he (s : ℂ) : iteratedDeriv n (fun t => ∑ i, f i s t) 0 = ∑ i, iteratedDeriv n (f i s) 0 :=
    iteratedDeriv_fun_sum (fun i _ => ((hf i).analytic s).contDiffAt)
  simp_rw [he]
  exact continuous_finsetSum _ fun i _ => (hf i).jet n

variable {L : ℕ}
local notation "I" => Fin (L+1)
abbrev ArrayP (L : ℕ) := Fin (L+1) → Fin (L+1) → Polynomial ℂ

def tracePlane (f : ℂ → ℂ) (p : ArrayP L) (α β s t : ℂ) :=
  ∑ k, ∑ i, (p k i).eval (f (s*t)) * f t^i.val * Complex.exp ((α+β*s)*t)^k.val

private theorem family {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (p : ArrayP L) (α β : ℂ) :
    Family (tracePlane f p α β) := by
  refine Family.sum fun k => Family.sum fun i => ?_
  have h₁ := Family.dilate (analytic_poly (p k i) hf) continuous_id
  have h₂ : Family (fun _ t => f t^i.val) := ⟨fun _ => hf.pow _,fun _ => continuous_const⟩
  have h₃ := Family.dilate ((show AnalyticAt ℂ Complex.exp 0 from analyticAt_cexp).pow k.val)
    (show Continuous (fun s : ℂ => α+β*s) by fun_prop)
  exact (h₁.mul h₂).mul h₃

private def restrict (p : ArrayP L) (x : ℂ) : Bivar :=
  ofFn (L+1) fun k => ofFn (L+1) fun i => (p k i).eval x

private theorem restrict_degree (p : ArrayP L) (x : ℂ) :
    (restrict p x).natDegree ≤ L ∧ innerDegree (restrict p x) ≤ L := by
  refine ⟨Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _),Finset.sup_le fun i _ => ?_⟩
  unfold restrict
  by_cases h : i < L+1
  · rw [ofFn_coeff_eq_val_of_lt _ h]
    exact Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _)
  rw [ofFn_coeff_eq_zero_of_ge _ (by omega),natDegree_zero]
  exact Nat.zero_le _

private theorem restrict_value (f : ℂ → ℂ) (p : ArrayP L) (α β : ℂ) :
    tracePlane f p α β 0 = fun t => value (restrict p (f 0)) (Complex.exp (α*t)) (f t) := by
  funext t
  rw [tracePlane,restrict,value,ofFn_eq_sum_monomial,eval₂_finsetSum]
  simp only [zero_mul,mul_zero,add_zero,eval₂_monomial]
  change _ = ∑ k : I, (ofFn (L+1) fun i => (p k i).eval (f 0)).eval (f t) * Complex.exp (α*t)^k.val
  simp only [ofFn_eq_sum_monomial,eval_finsetSum,eval_monomial,Finset.sum_mul]

private theorem order_le {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    analyticOrderAt f 0 ≤ (k : ℕ∞) ↔ ∃ j ≤ k, iteratedDeriv j f 0 ≠ 0 := by
  rw [← ENat.lt_coe_add_one_iff,← Nat.cast_one,←Nat.cast_add,
    ←not_le,natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf]
  push Not
  simp only [Nat.lt_succ_iff]

theorem trace_order {f : ℂ → ℂ} {M : ℕ} (hf : AnalyticAt ℂ f 0) (hf' : deriv f 0 ≠ 0)
    {α β : ℂ} (ht : ∀ P : Bivar, P ≠ 0 → P.natDegree ≤ L → innerDegree P ≤ L →
      ∃ j ≤ M, iteratedDeriv j (fun t => value P (Complex.exp (α*t)) (f t)) 0 ≠ 0)
    (n : ℕ) (p : ArrayP L) (hp : p ≠ 0) (hd : ∀ k i, (p k i).natDegree ≤ n) :
    ∃ s : ℂ, s ≠ 0 ∧ ∃ j ≤ n+M, iteratedDeriv j (tracePlane f p α β s) 0 ≠ 0 := by
  induction n using Nat.strong_induction_on generalizing p with | h n ih =>
  have hfam := family hf p α β
  by_cases hh : restrict p (f 0) = 0
  swap
  · obtain ⟨j,hj,h⟩ := ht _ hh (restrict_degree ..).1 (restrict_degree ..).2
    rw [←restrict_value f p α β] at h
    have h' := ((hfam.jet j).continuousAt.eventually_ne h).filter_mono
      (show 𝓝[≠] (0:ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    obtain ⟨s,hs,he⟩ := (eventually_mem_nhdsWithin.and h').exists
    exact ⟨s,hs,j,by omega,he⟩
  have hz (k i : I) : (p k i).eval (f 0) = 0 := by
    have h := congrArg (fun P : Bivar => (P.coeff k.val).coeff i.val) hh
    simpa only [restrict,ofFn_coeff_eq_val_of_lt _ k.isLt,ofFn_coeff_eq_val_of_lt _ i.isLt,coeff_zero] using h
  have hn : 0 < n := by
    by_contra! h
    apply hp
    funext k i
    have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero ((hd k i).trans h))
    have h' := hz k i
    rw [he,eval_C] at h'
    exact he.trans (by simp [h'])
  choose q hq using fun k i => dvd_iff_isRoot.mpr (hz k i)
  have hq' : q ≠ 0 := by
    intro he
    apply hp
    funext k i
    simp [hq k i,he]
  have hdeg (k i : I) : (q k i).natDegree ≤ n-1 := by
    by_cases h : q k i = 0
    · simp [h]
    have he := hd k i
    rw [hq k i,natDegree_mul (X_sub_C_ne_zero _) h,natDegree_X_sub_C] at he
    omega
  obtain ⟨s,hs,he⟩ := ih (n-1) (by omega) q hq' hdeg
  let g := fun t : ℂ => f (s*t)
  have hg : AnalyticAt ℂ g 0 := hf.comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero s)
  have hg' : deriv g 0 ≠ 0 := by
    have hd := hf.differentiableAt.hasDerivAt.comp_of_eq 0 ((hasDerivAt_id' 0).const_mul s) (mul_zero s).symm
    rw [show deriv g 0 = deriv f 0 * (s*1) from hd.deriv,mul_one]
    exact mul_ne_zero hf' hs
  have hmul : tracePlane f p α β s = (fun t => g t - g 0) * tracePlane f q α β s := by
    funext t
    simp only [Pi.mul_apply,tracePlane,hq,eval_mul,eval_sub,eval_X,eval_C,g,mul_zero,
      Finset.mul_sum,mul_assoc]
  have hfq := (family hf q α β).analytic s
  refine ⟨s,hs,(order_le (hfam.analytic s) _).mp ?_⟩
  rw [hmul,analyticOrderAt_mul (hg.fun_sub analyticAt_const) hfq,
    hg.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hg',show n+M = 1+(n-1+M) by omega,Nat.cast_add,Nat.cast_one]
  exact add_le_add le_rfl ((order_le hfq _).mpr he)

end
end ZilberPink.Schneider.ExpPeriod.Vector

namespace ZilberPink.Schneider.ExpPeriod.Vector

open Polynomial CauchyJet Legendre.AtInfinity Legendre.CuspBalance
noncomputable section

variable {L : ℕ} {D : Curve} {α β : ℂ}
local notation "I" => Fin (L+1)

private def array (c : Curve.Table L) : ArrayP L :=
  fun k i => ofFn (L+1) fun j => (c i j k:ℂ)

private theorem array_ne {c : Curve.Table L} (h : c ≠ 0) : array c ≠ 0 := by
  intro he
  apply h
  funext i j k
  have h' := congrArg (fun p : ArrayP L => (p k i).coeff j.val) he
  simpa [array,ofFn_coeff_eq_val_of_lt _ j.isLt] using h'

private theorem trace_ray (u α β s : ℂ) (c : Curve.Table L) :
    tracePlane (fun t => D.xFn (u+t)) (array c) α β s = ray D c u α β s := by
  funext t
  unfold tracePlane array ray Curve.planeValue
  simp only [ofFn_eq_sum_monomial,eval_finsetSum,eval_monomial,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem order_left (u : D.Center) (hα : α ≠ 0) (c : Curve.Table L) (hc : c ≠ 0) :
    ∃ s : ℂ, s ≠ 0 ∧ ∃ j ≤ L+(L+2)^6, coefficient (ray D c u.z α β s) j ≠ 0 := by
  let f := fun t => D.xFn (u.z+t)
  have hf : AnalyticAt ℂ f 0 := (D.x_analytic u.regular).comp_of_eq
    (analyticAt_const.add analyticAt_id) (add_zero _)
  have hd : deriv f 0 ≠ 0 := by
    have he := (D.x_deriv u.regular).comp_of_eq 0 ((hasDerivAt_id' 0).const_add u.z) (add_zero _).symm
    rw [show deriv f 0 = D.yFn u.z/D.w*1 from he.deriv,mul_one]
    exact div_ne_zero u.hy D.hw
  have ht (P : Bivar) (h : P ≠ 0) (h₁ : P.natDegree ≤ L) (h₂ : innerDegree P ≤ L) :
      ∃ j ≤ (L+2)^6, iteratedDeriv j (fun t => value P (Complex.exp (α*t)) (f t)) 0 ≠ 0 := by
    simpa only [one_mul,f,Curve.xFn] using
      multiplicity D.L u.regular hα one_ne_zero (pow_ne_zero 2 D.hw) L P h h₁ h₂
  obtain ⟨s,hs,j,hj,he⟩ := trace_order hf hd (β:=β) ht L (array c) (array_ne hc)
    (fun _ _ => Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _))
  rw [show tracePlane f (array c) α β s = ray D c u.z α β s from trace_ray ..] at he
  exact ⟨s,hs,j,hj,mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))) he⟩

private theorem analytic (u : D.Center) (c : Curve.Table L) (α β s : ℂ) :
    AnalyticAt ℂ (ray D c u.z α β s) 0 := by
  have hf : AnalyticAt ℂ (fun t => D.xFn (u.z+t)) 0 := (D.x_analytic u.regular).comp_of_eq
    (analyticAt_const.add analyticAt_id) (add_zero _)
  have hg := D.line_analytic (u:=u.z) (β:=s) (z:=0) (by simpa using u.regular)
  have hh : AnalyticAt ℂ (fun t : ℂ => Complex.exp ((α+β*s)*t)) 0 :=
    (analyticAt_const.mul analyticAt_id).cexp
  unfold ray Curve.planeValue
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    Finset.analyticAt_fun_sum _ fun k _ => (((analyticAt_const.mul (hf.pow _)).mul (hg.pow _)).mul (hh.pow _))

theorem nonzero_jet (u : D.Center) (h : α ≠ 0 ∨ β ≠ 0) (c : Curve.Table L) (hc : c ≠ 0) :
    ∃ j ≤ L+(L+2)^6, ∃ s, coefficient (ray D c u.z α β s) j ≠ 0 := by
  rcases h with h | h
  · obtain ⟨s,_,j,hj,he⟩ := order_left u h c hc (β:=β)
    exact ⟨j,hj,s,he⟩
  let c' := fun i j : I => c j i
  have hc' : c' ≠ 0 := by
    intro he
    apply hc
    funext i j
    exact congrFun (congrFun he j) i
  obtain ⟨s,hs,j,hj,he⟩ := order_left u h c' hc' (β:=α)
  have ht : ray D c' u.z β α s = fun t => ray D c u.z α β s⁻¹ (s*t) := by
    funext t
    unfold ray Curve.planeValue
    rw [show s⁻¹*(s*t) = t by field_simp,
      show (α+β*s⁻¹)*(s*t) = (β+α*s)*t by field_simp;ring,Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    unfold c'
    ring
  rw [ht,Germ.coefficient_dilate (analytic u c α β s⁻¹)] at he
  exact ⟨j,hj,s⁻¹,right_ne_zero_of_mul he⟩

end
end ZilberPink.Schneider.ExpPeriod.Vector
