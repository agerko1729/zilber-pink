import ZilberPink.LegendreModularOrbits
import ZilberPink.NodeHeckeNorm
import ZilberPink.NodeHeckeSheet
import ZilberPink.ParameterIntegral
import ZilberPink.PeriodRationalFixed

/-!
# The discriminant multiplier at the cusp

The factor in the denominator has a simple zero in the classical
parameter. On each triangular sheet the numerator uses integral
coefficients and a root of unity. Multiplication by the twelfth
power of the determinant clears the constant denominator.
-/

namespace ZilberPink.Legendre.CM.Node

open Filter Function
open scoped Topology
noncomputable section

private theorem disc_product {z : ℂ} (hz : 0 < z.im) :
    disc z = q z * Delta.unit (q z) := by
  rw [disc,lift,UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  exact Delta.disc_eq hz

variable {N : ℕ} (hN : 0 < N)
include hN

private theorem q_power (z : ℂ) : Q N z ^ (2*N) = q z := by
  rw [Nat.mul_comm,pow_mul,Delta.Q_pow hN,q]

private theorem q_phase (A : Rep N) (z : ℂ) :
    q (frac A.mat z) = A.phase * Q N z ^ (A.triple.1 * A.triple.1 * 2) := by
  rw [(repSheet hN A).q_sheet z]
  exact congrArg (· * Q N z ^ (A.triple.1 * A.triple.1 * 2))
    (pow_right_comm (Q A.triple.2.2 1) A.triple.2.1 2)

private theorem cleared_slash (A : Rep N) (c : ℂ) :
    (fun z => (c / (A.triple.2.2 : ℂ)^12) *
      (q (frac A.mat z) * Delta.unit (q (frac A.mat z))) * (Delta.unit (q z))⁻¹)
      =ᶠ[cusp] cleared (Q N) (2*N) (fun z => c * slash A.mat z) := by
  filter_upwards [cusp_pos] with z hz
  have he : row A.mat z 1 = (A.triple.2.2 : ℂ) := by
    simp [row,A.low,← (A.entries hN).2.2]
  rw [cleared,q_power hN,slash,he,disc_product hz,disc_product (frac_pos (A.det_pos hN) hz)]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp [q_ne z]

private theorem q_series {F : ℂ → ℂ} (S : Sheet N F) : Expansion cusp (Q N) (q ∘ F) := by
  refine ((Expansion.const (O.pow_mem S.int 2)).mul
    ((Expansion.parameter (Q_limit hN) (.of_forall (Q_ne N))).pow (S.k*2))).congr' ?_
  exact .of_forall fun z => (S.q_sheet z).symm

theorem slash_expansion (A : Rep N) :
    Expansion cusp (Q N) (cleared (Q N) (2*N) (fun z => (N:ℂ)^12 * slash A.mat z)) := by
  have hd : (A.triple.2.2 : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt (A.triple_prop hN).2))
  have he : (N:ℂ)^12 / (A.triple.2.2 : ℂ)^12 ∈ O := by
    have h : (N:ℂ) = (A.triple.1 : ℂ) * (A.triple.2.2 : ℂ) := by
      exact_mod_cast (A.triple_prop hN).1.symm
    rw [h,mul_pow,mul_div_cancel_right₀ _ (pow_ne_zero _ hd)]
    exact O.pow_mem (O.natCast_mem _) _
  have hu {F : ℂ → ℂ} (S : Sheet N F) :
      Expansion cusp (Q N) (fun z => Delta.unit (q (F z))) :=
    Delta.unit_series S.q_sheet_limit (.of_forall fun z => q_ne _) (.of_forall (Q_ne N))
      (q_series hN S)
  have hf := (q_series hN (repSheet hN A)).mul (hu (repSheet hN A))
  have hi := (hu (idSheet hN)).inv (Delta.unit_limit q_limit) one_ne_zero (by simp)
  exact (((Expansion.const he).mul hf).mul hi).congr' (cleared_slash hN A _)

theorem paired_slash {σ : ℂ ≃+* ℂ} {A B : Rep N}
    (ha : B.triple.1 = A.triple.1) (hd : B.triple.2.2 = A.triple.2.2) (hb : B.phase = σ A.phase) :
    PairedLaurent N σ (slash A.mat) (slash B.mat) := by
  have hp := Paired.param (σ:=σ) (Q_limit hN) (Q_ne N)
  have hq : Paired (Q N) σ q q := by
    simpa only [q_power hN] using hp.pow (2*N)
  have hf : Paired (Q N) σ (q ∘ frac A.mat) (q ∘ frac B.mat) := by
    simpa only [comp_def,q_phase hN,ha,hb] using
      (Paired.const A.phase).mul (hp.pow (A.triple.1 * A.triple.1 * 2))
  have hs := Delta.paired_unit (Q_limit hN) (Q_ne N) hf
    (repSheet hN A).q_sheet_limit (repSheet hN B).q_sheet_limit (fun _ => q_ne _) (fun _ => q_ne _)
  have ht := Delta.paired_unit (Q_limit hN) (Q_ne N) hq q_limit q_limit q_ne q_ne
  have hi := ht.inv (Delta.unit_limit q_limit) (Delta.unit_limit q_limit)
  have hc : Paired (Q N) σ (fun _ => 1 / (A.triple.2.2 : ℂ)^12) (fun _ => 1 / (B.triple.2.2 : ℂ)^12) := by
    rw [show 1 / (B.triple.2.2 : ℂ)^12 = σ (1 / (A.triple.2.2 : ℂ)^12) by
      rw [hd,map_div₀,map_one,map_pow,map_natCast]]
    exact Paired.const _
  have h := ((hc.mul (hf.mul hs)).mul hi).congr' (cleared_slash hN A 1) (cleared_slash hN B 1)
  exact ⟨2*N,by simpa only [one_mul] using h⟩

end
end ZilberPink.Legendre.CM.Node

/-!
## Simultaneous transport of the modular invariant and the discriminant multiplier

The two cusp expansions use the same permutation of triangular
representatives. Comparing products of linear combinations preserves
the pairing of their values at an ordinary point.
-/

namespace ZilberPink.Legendre.CM

open Delta MatrixGroups
noncomputable section

variable {N : ℕ} {σ : ℂ ≃+* ℂ}

theorem PairedLaurent.add {f g F G : ℂ → ℂ} (h : PairedLaurent N σ f g)
    (k : PairedLaurent N σ F G) (hN : 0 < N) :
    PairedLaurent N σ (fun z => f z + F z) (fun z => g z + G z) := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := k
  have hq := Paired.param (σ:=σ) (Q_limit hN) (Q_ne N)
  refine ⟨n+m,((hn.mul (hq.pow m)).add (hm.mul (hq.pow n))).congr' ?_ ?_⟩ <;>
    exact .of_forall fun _ => by unfold cleared; rw [pow_add]; ring

private theorem paired_invariant (hN : 0 < N) {A B : Rep N} (ha : B.triple.1 = A.triple.1)
    (hd : B.triple.2.2 = A.triple.2.2) (hb : B.phase = σ A.phase) :
    PairedLaurent N σ (J ∘ frac A.mat) (J ∘ frac B.mat) := by
  have ht (D : Rep N) : frac D.mat = triangle D.triple.1 D.triple.2.1 D.triple.2.2 := by
    obtain ⟨h₁,h₂,h₃⟩ := D.entries hN
    ext z
    simp [triangle,frac,row,D.low,←h₁,←h₂,←h₃]
  rw [ht,ht,ha,hd]
  unfold Rep.phase at hb
  rw [hd] at hb
  exact paired_triangle hN (A.triple_prop hN).1 hb.symm

namespace Node

theorem analytic_slash {A : MatZ} {z : ℂ} (hA : 0 < A.det) (hz : 0 < z.im) :
    AnalyticAt ℂ (slash A) z := by
  have hr : AnalyticAt ℂ (fun t => row A t 1) z :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  exact ((lift_analytic CuspForm.discriminant (frac_pos hA hz)).comp (analytic_frac hA hz)).div
    ((hr.pow 12).mul (lift_analytic CuspForm.discriminant hz))
    (mul_ne_zero (pow_ne_zero _ (row_ne hA hz)) (disc_ne hz))

private def jointProduct (N : ℕ) (u v z : ℂ) :=
  ∏ A : Rep N, (u - (J (frac A.mat z) + v * slash A.mat z))

private theorem modular_jointProduct (hN : 0 < N) (u v : ℂ) : Modular (jointProduct N u v) := by
  apply modular_of_action
  · intro z hz
    refine Finset.analyticAt_fun_prod _ fun A _ => ?_
    have hA := A.det_pos hN
    exact analyticAt_const.sub (((modular_J.analytic _ (frac_pos hA hz)).comp (analytic_frac hA hz)).add
      (analyticAt_const.mul (analytic_slash hA hz)))
  intro g z hz
  have hg : 0 < (g : MatZ).det := by rw [g.property]; exact zero_lt_one
  obtain ⟨e,he⟩ := Rep.exists_perm hN g
  rw [jointProduct,jointProduct,←Equiv.prod_comp e (fun A => u - (J (frac A.mat z) + v * slash A.mat z))]
  refine Finset.prod_congr rfl fun A _ => ?_
  obtain ⟨a,ha⟩ := he A
  rw [←frac_mul _ hg hz,slash_right _ g hz,ha,modular_J.frac_mul a ((e A).det_pos hN) hz,
    slash_left a ((e A).det_pos hN) hz]


private theorem paired_jointProduct (hN : 0 < N) (σ : ℂ ≃+* ℂ) (u v : ℂ) :
    PairedLaurent N σ (jointProduct N u v) (jointProduct N (σ u) (σ v)) := by
  obtain ⟨e,he⟩ := Rep.galois_perm hN σ
  have hk : jointProduct N (σ u) (σ v) =
      fun z => ∏ A : Rep N, (σ u - (J (frac (e A).mat z) + σ v * slash (e A).mat z)) := by
    ext z
    exact (Equiv.prod_comp e (fun A => σ u - (J (frac A.mat z) + σ v * slash A.mat z))).symm
  rw [hk]
  refine PairedLaurent.prod ?_ Finset.univ
  intro A
  obtain ⟨ha,hd,hb⟩ := he A
  exact ((paired_invariant hN ha hd hb).add
    ((PairedLaurent.const v).mul (paired_slash hN ha hd hb)) hN).const_sub hN u

variable {A : MatZ} {z w : ℂ}

/-- Both values move to the same sheet, with unchanged determinant. -/
theorem exists_map_slash (hA : 0 < A.det) (hz : 0 < z.im) (hw : 0 < w.im) (he : σ (J z) = J w) :
    ∃ B : MatZ, B.det = A.det ∧ σ (J (frac A z)) = J (frac B w) ∧ σ (slash A z) = slash B w := by
  let N := A.det.toNat
  have hN : 0 < N := by unfold N; omega
  have hdet : A.det = N := by unfold N; omega
  obtain ⟨C,g,hC⟩ := Rep.exists_of_det hN A hdet
  have hv (v : ℂ) : ∃ B : Rep N,
      σ (J (frac A z)) + v * σ (slash A z) = J (frac B.mat w) + v * slash B.mat w := by
    let u := J (frac A z) + σ.symm v * slash A z
    have h₀ : jointProduct N u (σ.symm v) z = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ C) ?_
      dsimp only [u]
      rw [hC,modular_J.frac_mul g (C.det_pos hN) hz,slash_left g (C.det_pos hN) hz,sub_self]
    have h := (paired_jointProduct hN σ u (σ.symm v)).modular_value hN
      (modular_jointProduct hN u _) (modular_jointProduct hN (σ u) _) hz hw he
    rw [h₀,map_zero,RingEquiv.apply_symm_apply] at h
    obtain ⟨B,_,hB⟩ := Finset.prod_eq_zero_iff.mp h.symm
    exact ⟨B,by simpa only [u,map_add,map_mul,RingEquiv.apply_symm_apply] using sub_eq_zero.mp hB⟩
  choose B hB using hv
  obtain ⟨v,t,hne,ht⟩ := Finite.exists_ne_map_eq_of_infinite B
  have h := hB v
  have k := hB t
  rw [←ht] at k
  have hm : (v-t) * (σ (slash A z) - slash (B v).mat w) = 0 := by linear_combination h-k
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hne))
  rw [hs] at h
  exact ⟨(B v).mat,(B v).det.trans hdet.symm,add_right_cancel h,hs⟩

/-- Prescribe the output period up to modular equivalence. -/
theorem exists_map_slash_of_frac (hA : 0 < A.det) (hz : 0 < z.im) (hw : 0 < w.im)
    (he : σ (J z) = J w) {v : ℂ} (hv : 0 < v.im) (hf : σ (J (frac A z)) = J v) :
    ∃ B : MatZ, B.det = A.det ∧ frac B w = v ∧ σ (slash A z) = slash B w := by
  obtain ⟨B,hB,hj,hs⟩ := exists_map_slash hA hz hw he
  have hp := hB.symm ▸ hA
  obtain ⟨g,hg⟩ := (J_eq_iff hv (frac_pos hp hw)).mp (hf.symm.trans hj)
  exact ⟨(g : MatZ) * B,by rw [Matrix.det_mul,g.property,one_mul,hB],
    (frac_mul _ hp hw).trans hg,hs.trans (slash_left g hp hw).symm⟩

open Coordinates.UpperCharts

private theorem quadratic_deriv_zero (hz : 0 < z.im) (hn : ¬ QuadraticSlope z) (a b c : ℤ)
    (he : (a:ℂ) * z^2 + b*z + c = 0) : 2 * (a:ℂ) * z + b = 0 := by
  by_cases ha : a = 0
  · have h := congrArg Complex.im he
    have ht : (b:ℝ) * z.im = 0 := by simpa [ha,Complex.mul_im] using h
    have hb : b = 0 := by exact_mod_cast (mul_eq_zero.mp ht).resolve_right hz.ne'
    simp [ha,hb]
  have h : (a:ℂ) ≠ 0 := by exact_mod_cast ha
  exfalso
  apply hn
  refine ⟨-(b:ℚ)/a,-(c:ℚ)/a,?_⟩
  push_cast
  field_simp
  linear_combination he

/-- Away from quadratic periods equality of two fractional-linear maps
at one point forces equality of their derivatives there. -/
theorem slash_eq_of_frac {B : MatZ} (hA : 0 < A.det) (hB : B.det = A.det)
    (hz : 0 < z.im) (hn : ¬ QuadraticSlope z) (he : frac B z = frac A z) :
    slash B z = slash A z := by
  let a := B 0 0 * A 1 0 - A 0 0 * B 1 0
  let b := B 0 0 * A 1 1 + B 0 1 * A 1 0 - A 0 0 * B 1 1 - A 0 1 * B 1 0
  let c := B 0 1 * A 1 1 - A 0 1 * B 1 1
  have hp : (a:ℂ)*z^2 + b*z + c = 0 := by
    have h := (div_eq_div_iff (row_ne (hB.symm ▸ hA) hz) (row_ne hA hz)).mp he
    dsimp only [a,b,c,row] at h ⊢
    push_cast
    linear_combination h
  have hd := quadratic_deriv_zero hz hn a b c hp
  have ht : (B.det:ℂ) * row A z 1 ^ 2 = (A.det:ℂ) * row B z 1 ^ 2 := by
    simp only [a,b,c,row,Matrix.det_fin_two,Int.cast_sub,Int.cast_add,Int.cast_mul] at hp hd ⊢
    linear_combination
      ((A 1 0:ℂ)*z + A 1 1) * ((B 1 0:ℂ)*z + B 1 1) * hd -
      (2*(A 1 0:ℂ)*(B 1 0:ℂ)*z + (A 1 0:ℂ)*(B 1 1:ℂ) + (B 1 0:ℂ)*(A 1 1:ℂ)) * hp
  rw [hB] at ht
  have hd' : (A.det:ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hh := mul_left_cancel₀ hd' ht
  rw [slash,slash,he,show (12:ℕ) = 2*6 from rfl,pow_mul,pow_mul,hh]

/-- The multiplier is rational over the two invariant values at a
nonquadratic period. Neither invariant has to be algebraic. -/
theorem slash_mem_field (K : IntermediateField ℚ ℂ) (hA : 0 < A.det)
    (hz : 0 < z.im) (hn : ¬ QuadraticSlope z) (hx : J z ∈ K) (hy : J (frac A z) ∈ K) :
    slash A z ∈ K := by
  apply AffineTest.mem_field_of_fixed K
  intro σ hσ
  obtain ⟨B,hB,hf,hs⟩ := exists_map_slash_of_frac hA hz hz (hσ _ hx) (frac_pos hA hz) (hσ _ hy)
  exact hs.trans (slash_eq_of_frac hA hB hz hn hf)

end Node
end
end ZilberPink.Legendre.CM

/-!
## Clearing one denominator for a modular discriminant ratio

Scaling all roots by the cusp parameter bounds the degree of
each coefficient in the modular invariant by its codegree.
-/

namespace ZilberPink.Legendre.CM.Node

open Function Set Filter Polynomial MatrixGroups
open scoped Topology
noncomputable section

variable {I : Type} {N : ℕ}

private theorem prod_coeff {D : (ℂ → ℂ) → Prop} (h₀ : D (fun _ => 0)) (h₁ : D (fun _ => 1))
    (hD : ∀ {f g h}, D f → D g → D h → D (fun z => f z - g z * h z))
    {a : I → ℂ → ℂ} (ha : ∀ i, D (a i)) (s : Finset I) (k : ℕ) :
    D (fun z => (∏ i ∈ s, (X - C (a i z))).coeff k) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty,coeff_one]
    split
    · exact h₁
    exact h₀
  | @insert i s hi ih =>
    let p := fun z => ∏ j ∈ s, (X - C (a j z))
    have hu : D (fun z => (X * p z).coeff k) := by
      cases k with
      | zero => simp only [coeff_X_mul_zero]; exact h₀
      | succ k => simp only [coeff_X_mul]; exact ih k
    simp only [Finset.prod_insert hi,sub_mul,coeff_sub,coeff_C_mul]
    exact hD hu (ha i) (ih k)

private theorem scale_prod (a : I → ℂ) (b : ℂ) (s : Finset I) :
    (∏ i ∈ s, (X - C (a i))).scaleRoots b = ∏ i ∈ s, (X - C (b * a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,one_scaleRoots]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,mul_scaleRoots_of_noZeroDivisors,
      X_sub_C_scaleRoots,ih,mul_comm (a i)]

def multiplierEquation (N : ℕ) (z : ℂ) : Polynomial ℂ :=
  ∏ A : Rep N, (X - C ((N:ℂ)^12 * slash A.mat z))

theorem multiplierEquation_monic (N : ℕ) (z : ℂ) : (multiplierEquation N z).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem multiplierEquation_degree (N : ℕ) (z : ℂ) :
    (multiplierEquation N z).natDegree = Fintype.card (Rep N) := by
  rw [multiplierEquation,natDegree_prod _ _ (fun _ _ => X_sub_C_ne_zero _)]
  simp only [natDegree_X_sub_C,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]

variable (hN : 0 < N)

include hN in
private theorem modular_coeff (k : ℕ) : Modular (fun z => (multiplierEquation N z).coeff k) := by
  apply modular_of_action
  · intro z hz
    apply prod_coeff (D:=fun f => AnalyticAt ℂ f z) analyticAt_const analyticAt_const
      (fun h h' h'' => h.sub (h'.mul h''))
    intro A
    exact analyticAt_const.mul (analytic_slash (A.det_pos hN) hz)
  intro g z hz
  apply congrArg (fun p : Polynomial ℂ => p.coeff k)
  obtain ⟨e,he⟩ := Rep.exists_perm hN g
  rw [multiplierEquation,multiplierEquation,←Equiv.prod_comp e (fun A => X - C ((N:ℂ)^12 * slash A.mat z))]
  refine Finset.prod_congr rfl fun A _ => ?_
  obtain ⟨u,hu⟩ := he A
  rw [slash_right _ g hz,hu,slash_left _ ((e A).det_pos hN) hz]

include hN in
/-- The bound on the degree is coefficientwise, independent of
the determinant for each fixed codegree. -/
theorem polynomial_multiplier_coeff (k : ℕ) :
    ∃ p : Polynomial O, p.natDegree ≤ Fintype.card (Rep N) - k ∧
      ∀ z : ℂ, 0 < z.im → aeval (Delta.J z) p = (multiplierEquation N z).coeff k := by
  let m := Fintype.card (Rep N) - k
  have he : Expansion cusp (Q N) (cleared (Q N) (2*N*m) (fun z => (multiplierEquation N z).coeff k)) := by
    have h := prod_coeff (D:=Expansion cusp (Q N)) (Expansion.const O.zero_mem) (Expansion.const O.one_mem)
      (fun u v w => u.sub (v.mul w)) (slash_expansion hN) Finset.univ k
    apply h.congr'
    refine .of_forall fun z => ?_
    simp only [cleared]
    rw [←scale_prod (fun A : Rep N => (N:ℂ)^12 * slash A.mat z)]
    change ((multiplierEquation N z).scaleRoots (Q N z ^ (2*N))).coeff k = _
    rw [coeff_scaleRoots,multiplierEquation_degree,←pow_mul,mul_comm]
  obtain ⟨p,hp,he⟩ := (Delta.generator hN).polynomial (modular_coeff hN k) he
  exact ⟨p,Nat.le_of_mul_le_mul_left hp (by omega),he⟩

private theorem scaled_coeff_mem (S : Subring ℂ) [IsIntegrallyClosedIn S ℂ]
    {m x : ℂ} (hm : m ∈ S) (hx : m*x ∈ S) (p : Polynomial O) {k : ℕ} (hk : p.natDegree ≤ k) :
    aeval x p * m^k ∈ S := by
  rw [aeval_def,eval₂_eq_sum_range,Finset.sum_mul]
  refine S.sum_mem fun i hi => ?_
  have hi' : i ≤ k := by have := Finset.mem_range.mp hi; omega
  have hc : ((p.coeff i : O) : ℂ) ∈ S :=
    Subring.isIntegrallyClosedIn_iff.mp inferInstance (p.coeff i).property.tower_top
  rw [←Nat.add_sub_of_le hi',pow_add]
  rw [show algebraMap O ℂ (p.coeff i) * x^i * (m^i * m^(k-i)) =
    (p.coeff i : ℂ) * (m*x)^i * m^(k-i) by change (p.coeff i : ℂ) * _ * _ = _; ring]
  exact S.mul_mem (S.mul_mem hc (S.pow_mem hx i)) (S.pow_mem hm _)

include hN in
/-- Every denominator of the input invariant clears the normalized
ratio in every integrally closed subring of the complex numbers. -/
theorem scaled_slash_mem (S : Subring ℂ) [IsIntegrallyClosedIn S ℂ]
    {m z : ℂ} (hz : 0 < z.im) (hm : m ∈ S) (hx : m * Delta.J z ∈ S)
    (A : MatZ) (hA : A.det = N) : m * ((N:ℂ)^12 * slash A z) ∈ S := by
  let f := multiplierEquation N z
  have he : f.eval ((N:ℂ)^12 * slash A z) = 0 := by
    obtain ⟨B,g,hg⟩ := Rep.exists_of_det hN A hA
    unfold f multiplierEquation
    rw [eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ B)
    rw [eval_sub,eval_X,eval_C,hg,slash_left _ (B.det_pos hN) hz,sub_self]
  have hl : f.scaleRoots m ∈ lifts (algebraMap S ℂ) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro k
    obtain ⟨p,hp,hv⟩ := polynomial_multiplier_coeff hN k
    rw [coeff_scaleRoots,show f = multiplierEquation N z from rfl,multiplierEquation_degree,←hv z hz]
    exact ⟨⟨_,scaled_coeff_mem S hm hx p hp⟩,rfl⟩
  obtain ⟨p,hp,_,hmonic⟩ := lifts_and_degree_eq_and_monic hl
    ((monic_scaleRoots_iff m).mpr (multiplierEquation_monic N z))
  refine Subring.isIntegrallyClosedIn_iff.mp inferInstance ⟨p,hmonic,?_⟩
  rw [←eval_map,hp,scaleRoots_eval_mul,he,mul_zero]

end
end ZilberPink.Legendre.CM.Node
