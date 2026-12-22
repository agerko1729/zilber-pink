import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Complex.Basic
import ZilberPink.AndreModular
import ZilberPink.CMGaloisRoot
import ZilberPink.CMIndexDeterminant
import ZilberPink.CommonPole.Denominators
import ZilberPink.ComparisonOrbitLegendre
import ZilberPink.CuspBalanceHecke
import ZilberPink.Elliptic.Estimate
import ZilberPink.NodeHeckeRelation

namespace ZilberPink.Legendre

/-- A modular invariant in the parameter obtained by clearing the
common leading coefficient and denominators. -/
noncomputable def modularValue (den : ℤ) (t : ℂ) (P : Polynomial ℤ) : ℂ :=
  Polynomial.aeval t P / (den:ℂ)

end ZilberPink.Legendre

/-!
# Bounding a Hecke determinant from the conjugates of the invariants

The number field and its archimedean bounds concern the two
classical invariants. Their Legendre parameters can lie outside it.
-/

namespace ZilberPink.Legendre.ModularValuation

open NumberField CM IsogenyHeight Precision
open scoped NumberField
noncomputable section

private theorem cost_of_conjugates {K : Type} [Field K] [NumberField K] {B : ℝ} (hB : 1 ≤ B)
    {x : K} (hx : IsIntegral ℤ x) (h : ∀ τ : K →+* ℂ, ‖τ x‖ ≤ B) :
    parameterCost x ≤ (Module.finrank ℚ K:ℝ)*(1+Real.log B) := by
  have hf (w : FinitePlace K) : max (w x) 1 = 1 := by
    rw [←w.norm_embedding_eq]
    exact max_eq_right (FinitePlace.norm_le_one K w.maximalIdeal ⟨x,hx⟩)
  have hi (w : InfinitePlace K) : max (w x) 1 ≤ B := by
    rw [←w.norm_embedding_eq]
    exact max_le (h _) hB
  have he : Height.mulHeight₁ x ≤ B^Module.finrank ℚ K := by
    rw [NumberField.mulHeight₁_eq]
    simp only [hf,finprod_one,mul_one]
    rw [←InfinitePlace.sum_mult_eq,←Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod (fun _ _ => by positivity) fun w _ =>
      pow_le_pow_left₀ (by positivity) (hi w) _
  have hh := Real.log_le_log (Height.mulHeight₁_pos x) he
  rw [Real.log_pow,←Height.logHeight₁_eq_log_mulHeight₁] at hh
  unfold parameterCost
  linarith only [hh]

/-- The constants depend only on the common denominator, and CM values are included. -/
theorem scaled_index_bound {den : ℤ} (hden : den ≠ 0) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K]
      (σ : K →+* ℂ) (x y : K) (B : ℝ) (N : ℕ), 2 ≤ B → IsIntegral ℤ x → IsIntegral ℤ y →
      (∀ τ : K →+* ℂ, ‖τ x‖ ≤ B ∧ ‖τ y‖ ≤ B) → 0 < N → Correspondence N (σ x/den) (σ y/den) →
      (∀ M : ℕ, 0 < M → Correspondence M (σ x/den) (σ y/den) → N ≤ M) →
      (N:ℝ) ≤ C*((Module.finrank ℚ K:ℝ)*(2+Real.log B))^k := by
  obtain ⟨a,ha⟩ := uniform_parameter_cost
  obtain ⟨c,hc⟩ := determinantBound_iff_all.mp determinantBound
  let k := (a+1)*c
  let A := 2+(Module.finrank ℚ Gaussian.field:ℝ)
  have hA : 1 ≤ A := by unfold A; linarith only [Nat.cast_nonneg (α:=ℝ) (Module.finrank ℚ Gaussian.field)]
  let D := ‖(den:ℂ)‖
  have hD' : 1 ≤ D := by
    unfold D; rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hden
  let L := 1 + Real.log D
  have hL : 1 ≤ L := by unfold L; linarith only [Real.log_nonneg hD']
  refine ⟨((A+1)*L)^k,k,by positivity,?_⟩
  intro K _ _ σ x y B N hB hx hy h hN he hm
  let U := L*((Module.finrank ℚ K:ℝ)*(2+Real.log B))
  have hD : (1:ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have hU : 2 ≤ U := by
    unfold U
    have hg := Real.log_nonneg (by linarith : 1 ≤ B)
    exact (show 2 ≤ 2+Real.log B by linarith).trans
      ((le_mul_of_one_le_left (by positivity) hD).trans (le_mul_of_one_le_left (by positivity) hL))
  let b := ⌈A*U⌉₊
  have hl : A*U ≤ (b:ℝ) := Nat.le_ceil _
  have hb : 2 ≤ b := by exact_mod_cast hU.trans ((le_mul_of_one_le_left (by positivity) hA).trans hl)
  have hu : (b:ℝ) ≤ (A+1)*U := by
    have h' : (b:ℝ) < A*U+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have lift (z : K) (hz : IsIntegral ℤ z) (ht : ∀ τ : K →+* ℂ, ‖τ z‖ ≤ B) :
      ∃ u ∉ twice, jInvariant u = σ z/den ∧ Cost u (b^(a+1)) := by
    have hz' := cost_of_conjugates (by linarith : 1 ≤ B) hz ht
    have hd := cost_of_conjugates hD' (show IsIntegral ℤ (den:K) from (integralClosure ℤ K).intCast_mem den)
      (fun τ => by rw [map_intCast])
    have hi := Height.logHeight₁_mul_le z (den:K)⁻¹
    rw [Height.logHeight₁_inv,←div_eq_mul_inv] at hi
    have hs : parameterCost (z/den) ≤ U := by
      have hl' : 1+Real.log B+Real.log D ≤ L*(2+Real.log B) := by
        unfold L; nlinarith only [Real.log_nonneg hD',Real.log_nonneg (by linarith : 1 ≤ B)]
      unfold parameterCost U at *
      linarith only [hz',hd,hi,mul_le_mul_of_nonneg_left hl' (by positivity : (0:ℝ) ≤ Module.finrank ℚ K)]
    have hv := cost_of_field σ (z/den) ((mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ A)).trans hl)
    rw [map_div₀,map_intCast] at hv
    obtain ⟨u,h₀,h₁,hj⟩ := exists_jInvariant (σ z/den)
    have hp : u ∉ twice := by simp [twice,h₀,h₁]
    exact ⟨u,hp,hj,(ha hb hp (hj.symm ▸ hv)).mono (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))⟩
  obtain ⟨u,hu',eu,cu⟩ := lift x hx (fun τ => (h τ).1)
  obtain ⟨v,hv',ev,cv⟩ := lift y hy (fun τ => (h τ).2)
  rw [←eu,←ev] at he hm
  obtain ⟨hn,hr⟩ := matchIndex_spec hu' hv' ((periodMatch_iff_correspondence hu' hv').mpr ⟨N,hN,he⟩)
  have hbound : N ≤ b^k := by
    rw [show k = (a+1)*c from rfl,pow_mul]
    exact (hm _ hn hr).trans (hc (hb.trans (Nat.le_self_pow (by omega) _)) hu' hv' cu cv)
  rw [←mul_pow,mul_assoc]
  exact (show (N:ℝ) ≤ (b:ℝ)^k by exact_mod_cast hbound).trans (pow_le_pow_left₀ (by positivity) hu k)

/-- The constants are absolute, and CM values are included. -/
theorem index_bound_of_conjugates :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K]
      (σ : K →+* ℂ) (x y : K) (B : ℝ) (N : ℕ), 2 ≤ B → IsIntegral ℤ x → IsIntegral ℤ y →
      (∀ τ : K →+* ℂ, ‖τ x‖ ≤ B ∧ ‖τ y‖ ≤ B) → 0 < N → Correspondence N (σ x) (σ y) →
      (∀ M : ℕ, 0 < M → Correspondence M (σ x) (σ y) → N ≤ M) →
      (N:ℝ) ≤ C*((Module.finrank ℚ K:ℝ)*(2+Real.log B))^k := by
  simpa only [Int.cast_one,div_one] using scaled_index_bound (one_ne_zero : (1:ℤ) ≠ 0)

end
end ZilberPink.Legendre.ModularValuation

/-! Absorb logarithmic growth into a degree bound. -/

namespace ZilberPink.Legendre.ModularValuation

open CM Delta IsogenyHeight
noncomputable section

theorem absorb_translate_log (A C : ℝ) (hA : 2 ≤ A) (k : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (D R : ℝ), 1 ≤ R →
      R ≤ C*(D*(2+Real.log (A*(R+1)^2)))^k → R ≤ L*D^(2*k) := by
  let F := (2:ℝ)^(2*k)*((2*k).factorial:ℝ)*Real.exp (1+Real.log A/2)
  have hf : 0 < F := by unfold F;positivity
  refine ⟨(C^2+1)*2*F,by positivity,fun D R hR h => ?_⟩
  let t := 1+Real.log A/2+Real.log (R+1)
  have ht : 0 ≤ t := by unfold t;linarith [Real.log_nonneg (by linarith : 1 ≤ A),Real.log_nonneg (by linarith : 1 ≤ R+1)]
  have e : 2+Real.log (A*(R+1)^2) = 2*t := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
    unfold t;ring
  have he : Real.exp t = Real.exp (1+Real.log A/2)*(R+1) := by
    unfold t;rw [Real.exp_add,Real.exp_log (by positivity)]
  have hh := (div_le_iff₀ (by positivity : (0:ℝ)<(2*k).factorial)).mp
    (Real.pow_div_factorial_le_exp t ht (2*k))
  rw [he] at hh
  have hw : (2*t)^(2*k) ≤ F*(R+1) := by
    rw [mul_pow]
    convert mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 2^(2*k)) using 1
    unfold F;ring
  rw [e] at h
  have hd : 0 ≤ D^(2*k) := by rw [pow_mul];positivity
  have hsq : R*R ≤ ((C^2+1)*2*F*D^(2*k))*R := by
    calc
      _ = R^2 := (pow_two R).symm
      _ ≤ (C*(D*(2*t))^k)^2 := pow_le_pow_left₀ (by positivity) h _
      _ = C^2*D^(2*k)*(2*t)^(2*k) := by rw [mul_pow,←pow_mul,mul_pow,mul_comm k 2,mul_assoc]
      _ ≤ (C^2+1)*D^(2*k)*(F*(R+1)) := by gcongr;linarith
      _ ≤ (C^2+1)*D^(2*k)*(F*(2*R)) := by gcongr;linarith
      _ = _ := by ring
  exact le_of_mul_le_mul_right hsq (by positivity)

end
end ZilberPink.Legendre.ModularValuation

namespace ZilberPink.IncidenceCount

open Legendre CM Coordinates Factors ModularValuation Set
noncomputable section

/-- Positive Hecke correspondence between classical modular invariants. -/
def relatedJ (x y : ℂ) : Prop := ∃ n, 0 < n ∧ Correspondence n x y

end
end ZilberPink.IncidenceCount

/-!
# Arithmetic bounds on polynomial families of elliptic matches

At a pole of the parameter, two monic polynomials of the same positive
degree have relatively close values. The minimum determinant clears the
denominator of the parameter, even before algebraicity is known.
-/

namespace ZilberPink.IncidenceCount

open Legendre CM ModularValuation IsogenyHeight Polynomial
noncomputable section

theorem monic_at_pole (V : ValuationSubring ℂ) {t : ℂ} (ht : t ∉ V)
    {P : Polynomial ℤ} (hP : P.Monic) {d : ℕ} (hd : P.natDegree = d+1) :
    ∃ c ∈ V, aeval t P = t^d*(t+c) := by
  have ht₀ : t ≠ 0 := fun h => ht (h ▸ V.zero_mem)
  have hv := V.nonunits_subset (V.inv_mem_nonunits_iff.mpr (.inr ht))
  let c := ∑ i ∈ Finset.range (d+1), (P.coeff i:ℂ) * t⁻¹^(d-i)
  refine ⟨c,V.toSubring.sum_mem (fun i _ =>
    V.toSubring.mul_mem (intCast_mem V.toSubring _) (V.toSubring.pow_mem hv _)),?_⟩
  rw [aeval_eq_sum_range,Finset.sum_range_succ,hP.coeff_natDegree,one_smul,hd,pow_succ,mul_add,add_comm]
  congr 1
  unfold c
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [zsmul_eq_mul,inv_pow_sub₀ ht₀ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  field_simp

private theorem poly_close_raw (V : ValuationSubring ℂ) {t : ℂ} (ht : t ∉ V)
    {P Q : Polynomial ℤ} (hP : P.Monic) (hQ : Q.Monic)
    (hd : 0 < P.natDegree) (he : Q.natDegree = P.natDegree) :
    let u := (aeval t Q-aeval t P)/aeval t P
    aeval t P ∉ V ∧ u ∈ V.nonunits ∧ u*t ∈ V := by
  have ht₀ : t ≠ 0 := fun h => ht (h ▸ V.zero_mem)
  have hi := V.inv_mem_nonunits_iff.mpr (.inr ht)
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨c,hc,ec⟩ := monic_at_pole V ht hP hd
  obtain ⟨e,he',ee⟩ := monic_at_pole V ht hQ (he.trans hd)
  have hs : t+c ∉ V := fun h => ht (by simpa using V.toSubring.sub_mem h hc)
  have hs₀ : t+c ≠ 0 := fun h => hs (h ▸ V.zero_mem)
  have hu := V.inv_mem_nonunits_iff.mpr (.inr hs)
  have hv : t/(t+c) ∈ V := by
    rw [show t/(t+c) = 1-c*(t+c)⁻¹ by field_simp;ring]
    exact V.toSubring.sub_mem V.one_mem (V.toSubring.mul_mem hc (V.nonunits_subset hu))
  dsimp only
  rw [ec,ee,show (t^d*(t+e)-t^d*(t+c))/(t^d*(t+c)) = (e-c)/(t+c) by field_simp;ring]
  have h := V.toSubring.sub_mem he' hc
  refine ⟨fun k => hs ?_,mul_nonunit V h hu,?_⟩
  · simpa only [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero d ht₀)] using
      V.toSubring.mul_mem (V.toSubring.pow_mem (V.nonunits_subset hi) d) k
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact V.toSubring.mul_mem h hv

private theorem poly_close {den : ℤ} (hden : den ≠ 0) (V : ValuationSubring ℂ) {t : ℂ} (ht : t ∉ V)
    {P Q : Polynomial ℤ} (hP : P.Monic) (hQ : Q.Monic)
    (hd : 0 < P.natDegree) (he : Q.natDegree = P.natDegree) :
    let u := (modularValue den t Q-modularValue den t P)/modularValue den t P
    modularValue den t P ∉ V ∧ u ∈ V.nonunits ∧ u*t ∈ V := by
  obtain ⟨hx,hu,hv⟩ := poly_close_raw V ht hP hQ hd he
  have hn : (den:ℂ) ≠ 0 := Int.cast_ne_zero.mpr hden
  simp only [modularValue,←sub_div,div_div_div_cancel_right₀ hn]
  refine ⟨fun h => hx ?_,hu,hv⟩
  simpa only [div_mul_cancel₀ _ hn] using V.toSubring.mul_mem h (intCast_mem V.toSubring den)

section
variable {den : ℤ} (hden : den ≠ 0) {P Q : Polynomial ℤ} (hP : P.Monic) (hQ : Q.Monic)
    (hd : 0 < P.natDegree) (he : Q.natDegree = P.natDegree) {t : ℂ} {N : ℕ}
    (hne : modularValue den t P ≠ modularValue den t Q) (hN : 0 < N) (h : Correspondence N (modularValue den t P) (modularValue den t Q))
    (hm : ∀ M : ℕ, 0 < M → Correspondence M (modularValue den t P) (modularValue den t Q) → N ≤ M)
include hden hP hQ hd he hne hN h hm

/-- One off-diagonal match already implies algebraicity. -/
theorem poly_match_integral : IsIntegral ℤ ((N:ℂ)*t) := by
  change (N:ℂ)*t ∈ O.toSubring
  by_contra hh
  obtain ⟨V,_,hv⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hh
  have ht : t ∉ V := fun k => hv (V.toSubring.mul_mem (natCast_mem V.toSubring N) k)
  obtain ⟨hx,hu,ht'⟩ := poly_close hden V ht hP hQ hd he
  obtain ⟨p,a,hp,_,ha,heq,hw⟩ := close_support V hN h hm hne hx hu
  let u := (modularValue den t Q-modularValue den t P)/modularValue den t P
  have hu₀ : u ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne.symm) (fun e => hx (e ▸ V.zero_mem))
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.totient_pos.mpr (pow_pos hp.pos a)).ne'
  have hi : (p:ℂ)*t ∈ V := by
    rw [show (p:ℂ)*t = ((p:ℂ)/u^(p^a).totient)*u^k*(u*t) by rw [hk,pow_succ]; field_simp]
    exact V.toSubring.mul_mem (V.toSubring.mul_mem hw (V.toSubring.pow_mem (V.nonunits_subset hu) k)) ht'
  have hdiv : p ∣ N := heq.symm ▸ (dvd_pow_self p ha.ne').trans (dvd_pow_self _ (by decide : 2 ≠ 0))
  obtain ⟨n,rfl⟩ := hdiv
  rw [Nat.cast_mul,mul_comm (p:ℂ),mul_assoc] at hv
  exact hv (V.toSubring.mul_mem (natCast_mem V.toSubring n) hi)

theorem poly_pole_bound (ht : ¬IsIntegral ℤ t)
    {m : ℕ} (hp : 0 < m) (hi : IsIntegral ℤ ((m:ℂ)*t)) :
    N ≤ 4*(minpoly ℚ ((m:ℂ)*t)).natDegree^2 := by
  obtain ⟨V,_,hv⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (show t ∉ O.toSubring from ht)
  obtain ⟨hx,hu,_⟩ := poly_close hden V hv hP hQ hd he
  let u := (modularValue den t Q-modularValue den t P)/modularValue den t P
  have hj := hi.tower_top (A:=ℚ)
  let K := IntermediateField.adjoin ℚ {(m:ℂ)*t}
  letI := IntermediateField.adjoin.finiteDimensional hj
  have htk : t ∈ K := by
    have hh := K.mul_mem (K.inv_mem (natCast_mem K m)) (IntermediateField.mem_adjoin_simple_self ℚ ((m:ℂ)*t))
    simpa only [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hp.ne' : (m:ℂ) ≠ 0)] using hh
  have hmem (A : Polynomial ℤ) : modularValue den t A ∈ K := by
    apply K.div_mem _ (intCast_mem K den)
    rw [aeval_eq_sum_range]
    simp_rw [zsmul_eq_mul]
    exact K.sum_mem (fun i _ => K.mul_mem (intCast_mem K _) (K.pow_mem htk i))
  have hu' : u ∈ K := K.div_mem (K.sub_mem (hmem Q) (hmem P)) (hmem P)
  have ha : IsIntegral ℚ u := (IsIntegral.of_finite ℚ (⟨u,hu'⟩:K)).map K.val
  have hl := IntermediateField.finrank_le_of_le_right (IntermediateField.adjoin_simple_le_iff.mpr hu')
  rw [IntermediateField.adjoin.finrank ha,show Module.finrank ℚ K = _ from IntermediateField.adjoin.finrank hj] at hl
  exact (close_index_bound hN h hm hne V hx hu ha).trans (by gcongr)
end

theorem poly_match_algebraic {den : ℤ} (hden : den ≠ 0) {P Q : Polynomial ℤ} {t : ℂ}
    (hP : P.Monic) (hQ : Q.Monic)
    (hd : 0 < P.natDegree) (he : Q.natDegree = P.natDegree)
    (hne : modularValue den t P ≠ modularValue den t Q) (h : relatedJ (modularValue den t P) (modularValue den t Q)) : IsAlgebraic ℚ t := by
  classical
  let N := Nat.find h
  obtain ⟨hN,hn⟩ := Nat.find_spec h
  have hi := poly_match_integral hden hP hQ hd he hne hN hn (fun _ h₁ h₂ => Nat.find_min' h ⟨h₁,h₂⟩)
  have hq : IsIntegral ℚ (N:ℂ) := (integralClosure ℚ ℂ).natCast_mem N
  have hh : IsAlgebraic ℚ ((N:ℂ)⁻¹*((N:ℂ)*t)) := hq.isAlgebraic.inv.mul (hi.tower_top (A:=ℚ)).isAlgebraic
  simpa only [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN.ne' : (N:ℂ) ≠ 0)] using hh

/-- Sum of the absolute values of the integer coefficients. -/
def coeffSize (P : Polynomial ℤ) : ℝ :=
  ∑ i ∈ Finset.range (P.natDegree+1), ‖(P.coeff i:ℂ)‖

theorem poly_size {P : Polynomial ℤ} {t : ℂ} {B : ℝ}
    (hB : 1 ≤ B) (hp : coeffSize P ≤ B) (ht : ‖t‖ ≤ B) : ‖aeval t P‖ ≤ B^(P.natDegree+1) := by
  rw [aeval_eq_sum_range,pow_succ']
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hp (by positivity)))
  unfold coeffSize
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [zsmul_eq_mul,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) ht i).trans
    (pow_le_pow_right₀ hB (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))) (norm_nonneg _)

theorem modular_size {den : ℤ} (hden : den ≠ 0) {P : Polynomial ℤ} {t : ℂ} {B : ℝ}
    (hB : 1 ≤ B) (hp : coeffSize P ≤ B) (ht : ‖t‖ ≤ B) : ‖modularValue den t P‖ ≤ B^(P.natDegree+1) := by
  rw [modularValue,norm_div]
  have hd : 1 ≤ ‖(den:ℂ)‖ := by rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hden
  exact (div_le_self (norm_nonneg _) hd).trans (poly_size hB hp ht)

private theorem embedding_eval {K : Type} [Field K] (f : K →+* ℂ) (t : K) (P : Polynomial ℤ) :
    f (aeval t P) = aeval (f t) P := (aeval_algHom_apply f.toIntAlgHom t P).symm

/-- Bound the least determinant in terms of the degree and house of an integral parameter. -/
theorem integral_poly_index_le {den : ℤ} (hden : den ≠ 0) (d : ℕ) :
    ∃ (C : ℝ) (j : ℕ), 0 < C ∧ ∀ {P Q : Polynomial ℤ} {t : ℂ} {N : ℕ} {B : ℝ},
      P.natDegree ≤ d → Q.natDegree ≤ d → IsIntegral ℤ t → 2 ≤ B → coeffSize P ≤ B → coeffSize Q ≤ B →
      (∀ σ : ℂ ≃+* ℂ, ‖σ t‖ ≤ B) → 0 < N → Correspondence N (modularValue den t P) (modularValue den t Q) →
      (∀ M : ℕ, 0 < M → Correspondence M (modularValue den t P) (modularValue den t Q) → N ≤ M) →
      (N:ℝ) ≤ C*((minpoly ℚ t).natDegree*(2+Real.log B))^j := by
  obtain ⟨C,j,hC,h⟩ := scaled_index_bound hden
  refine ⟨C*((d:ℝ)+1)^j,j,by positivity,?_⟩
  intro P Q t N B hP hQ ht hB hp hq hg hN hn hm
  have hi := ht.tower_top (A:=ℚ)
  let K := IntermediateField.adjoin ℚ {t}
  letI := IntermediateField.adjoin.finiteDimensional hi
  letI : NumberField K := NumberField.of_module_finite ℚ K
  let f : K →+* ℂ := K.val.toRingHom
  let u : K := ⟨t,IntermediateField.mem_adjoin_simple_self ℚ t⟩
  have e (τ : K →+* ℂ) (p : Polynomial ℤ) : τ (aeval u p) = aeval (τ u) p := embedding_eval τ u p
  have hr : aeval u (minpoly ℤ t) = 0 := f.injective (by rw [map_zero,e];exact minpoly.aeval ℤ t)
  have hu : IsIntegral ℤ u := ⟨_,minpoly.monic ht,hr⟩
  have hv (p : Polynomial ℤ) : IsIntegral ℤ (aeval u p) := by
    rw [aeval_eq_sum_range]
    let L := integralClosure ℤ K
    exact L.sum_mem (fun i _ => L.zsmul_mem (hu.pow _) _)
  have hs (τ : K →+* ℂ) : ‖τ (aeval u P)‖ ≤ B^(d+1) ∧ ‖τ (aeval u Q)‖ ≤ B^(d+1) := by
    have he : aeval (τ u) (minpoly ℤ t) = 0 := by rw [←e,hr,map_zero]
    obtain ⟨σ,hσ⟩ := automorphism_of_integral_root ht (hu.map τ.toIntAlgHom) he
    change σ t = τ u at hσ
    rw [e,e,←hσ]
    have hB' : 1 ≤ B := by linarith
    exact ⟨(poly_size hB' hp (hg σ)).trans (pow_le_pow_right₀ hB' (Nat.add_le_add_right hP 1)),
      (poly_size hB' hq (hg σ)).trans (pow_le_pow_right₀ hB' (Nat.add_le_add_right hQ 1))⟩
  have eq (p : Polynomial ℤ) : f (aeval u p)/(den:ℂ) = modularValue den t p :=
    congrArg (·/(den:ℂ)) (embedding_eval f u p)
  have hD : 2 ≤ B^(d+1) := hB.trans (le_self_pow₀ (by linarith) (by omega))
  have hh := h K f (aeval u P) (aeval u Q) _ N hD (hv P) (hv Q) hs hN (by rwa [eq,eq]) (by rwa [eq,eq])
  rw [show Module.finrank ℚ K = _ from IntermediateField.adjoin.finrank hi,Real.log_pow,Nat.cast_add_one] at hh
  refine hh.trans ?_
  rw [mul_assoc,←mul_pow,mul_left_comm ((d:ℝ)+1)]
  have := Real.log_nonneg (by linarith : 1 ≤ B)
  gcongr
  nlinarith only [Nat.cast_nonneg (α:=ℝ) d]

end
end ZilberPink.IncidenceCount

namespace ZilberPink.Legendre

/-! A common base degree of d+1. The pole order of each
coordinate is a positive multiple of that degree. -/

structure WeightedPoly (d : ℕ) where
  p : Polynomial ℤ
  m : ℕ
  pos : 0 < m
  monic : p.Monic
  degree : p.natDegree = (d+1)*m

namespace WeightedPoly
variable {d : ℕ}

noncomputable def value (P : WeightedPoly d) (den : ℤ) (t : ℂ) :=
  modularValue (den^P.m) t P.p

noncomputable def mapped (P : WeightedPoly d) (den : ℤ) :=
  (P.p.map (algebraMap ℤ ℂ)) * Polynomial.C (((den^P.m:ℤ):ℂ)⁻¹)

@[simp] theorem eval_mapped (P : WeightedPoly d) (den : ℤ) (t : ℂ) :
    (P.mapped den).eval t = P.value den t := by
  rw [mapped,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_map,value,modularValue,
    Polynomial.aeval_def,div_eq_mul_inv]

theorem degree_pos (P : WeightedPoly d) : 0 < P.p.natDegree := by
  rw [P.degree]
  exact Nat.mul_pos (Nat.succ_pos d) P.pos

theorem p_injective : Function.Injective (WeightedPoly.p (d:=d)) := by
  rintro ⟨p,m,hm,hp,he⟩ ⟨q,n,hn,hq,hf⟩ h
  change p = q at h
  subst q
  have h' : m = n := Nat.mul_left_cancel (Nat.succ_pos d) (he.symm.trans hf)
  subst n
  rfl

end WeightedPoly
end ZilberPink.Legendre

namespace ZilberPink.IncidenceCount

open Legendre Polynomial
variable {den : ℤ} {d : ℕ}

theorem weighted_aut (σ : ℂ ≃+* ℂ) (t : ℂ) (P : WeightedPoly d) :
    σ (P.value den t) = P.value den (σ t) := by
  simp only [WeightedPoly.value,modularValue,map_div₀,map_intCast]
  rw [show σ (aeval t P.p) = aeval (σ t) P.p from (aeval_algHom_apply σ.toRingHom.toIntAlgHom t P.p).symm]

end ZilberPink.IncidenceCount

/-! Changing the scale of a period costs a fixed determinant. -/

namespace ZilberPink.Legendre.CM

open Delta
noncomputable section

variable {m n N : ℕ} {x y z w : ℂ}

theorem compose (hm : 0 < m) (hn : 0 < n) (h : Correspondence m x y) (g : Correspondence n y z) :
    Correspondence (m*n) x z := by
  obtain ⟨u,hu,ex,A,hA,ey⟩ := h
  obtain ⟨v,hv,ey',B,hB,ez⟩ := g
  have ha : 0 < A.det := by omega
  have hb : 0 < B.det := by omega
  have hyz : Correspondence n (J (frac A u)+768) (J (frac B v)+768) := by
    rw [ey]
    exact ⟨v,hv,ey',B,hB,rfl⟩
  obtain ⟨C,hC,h⟩ := (correspondence_iff_frac hn (frac_pos ha hu) (frac_pos hb hv)).mp hyz
  exact ⟨u,hu,ex,C*A,by rw [Matrix.det_mul,hA,hC,Nat.cast_mul,mul_comm],by rw [frac_mul _ ha hu,h,ez]⟩

theorem linked (hm : 0 < m) (hn : 0 < n) (hN : 0 < N)
    (hx : Correspondence m x z) (hy : Correspondence n y w) (h : Correspondence N x y) :
    Correspondence (m*n*N) z w := by
  rw [mul_right_comm]
  exact compose (Nat.mul_pos hm hN) hn (compose hm hN (Node.correspondence_symm hm hx) h) hy

theorem scale_match (hz : 0 < z.im) (m : ℕ) (i : ℤ) :
    Correspondence m (J z+768) (J (m*z+i)+768) := by
  let A : MatZ := !![(m:ℤ),i;0,1]
  refine ⟨z,hz,rfl,A,by simp [A,Matrix.det_fin_two],?_⟩
  rw [show frac A z = m*z+i by simp [A,frac,row]]

theorem scale_origin (hz : 0 < z.im) (m : ℕ) :
    Correspondence m (J z+768) (J (m*z)+768) := by
  simpa using scale_match hz m 0

theorem normalize_match (hm : 0 < m) (hn : 0 < n) (hN : 0 < N)
    (hz : 0 < z.im) (hw : 0 < w.im) (he : Correspondence N (J (m*z)+768) (J (n*w)+768)) :
    Correspondence (m*n*N) (J z+768) (J w+768) :=
  linked hm hn hN (Node.correspondence_symm hm (scale_origin hz m))
    (Node.correspondence_symm hn (scale_origin hw n)) he

end
end ZilberPink.Legendre.CM
