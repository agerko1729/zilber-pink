import ZilberPink.Elliptic.Height
import ZilberPink.ArithmeticAutomorphism
import ZilberPink.Elliptic.Estimate
import ZilberPink.ComparisonCostFiber
import ZilberPink.ModularDescentOrdinary
import ZilberPink.LegendreAutValues
import ZilberPink.ComparisonOrbitIndex
import ZilberPink.CommonPole.Arithmetic
import ZilberPink.NodeHeckeRelation
import ZilberPink.PointBounds.Conjugates

/-!
# Heights along Hecke correspondences

For two classical invariants $x,y$ related by a positive determinant
$N$, `Node.HeckeTarget.invariant_height_difference` proves
$|h(y)-h(x)| \le 12\log N + C$ with an absolute constant $C$.
Here $h$ is absolute logarithmic Weil height. See F. Pazuki,
[Modular invariants and isogenies](https://arxiv.org/abs/1611.01094),
Theorem 1.1, for explicit estimates. This
proof in terms of periods gives no numerical value for $C$.

For $w=Az$ take $s=N^{12}\Delta(w)/((cz+d)^{12}\Delta(z))$,
where $(c,d)$ is the bottom row of $A$, and set $J=j-768$.
A denominator for $J(z)$ clears both $s$ and $sJ(w)$ at each
finite place. At infinity reduce both periods, preserving
the norm of the ratio. On the fundamental domain $|cz+d|$
is bounded away from zero, and $|\Delta|\max(1,|J|)$
is bounded above and away from zero.

The product formula cancels $s$ across places. Absolute heights
are unchanged when adjoining $s$, which permits quadratic
periods as well. The chosen match need not be primitive.

Finally, `Elliptic.Estimate` bounds the least admissible determinant
polynomially in the joint field degree and the two heights.
Substitution gives `IncidenceCount.related_height_difference`.
For any fixed algebraic source, `fixed_related_log_height` bounds
the target height by a constant times one plus the logarithm
of the degree of the target alone.

## An integral equation for the discriminant ratio times the target invariant

This adapts the multiplier product from `Elliptic.Discriminant`. The pole on
the target sheet cancels against the target discriminant. Hence the source
invariant still suffices to clear the product's denominators.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget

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

private theorem target_expansion (A : Rep N) :
    Expansion cusp (Q N) (cleared (Q N) (2*N) (fun z => (N:ℂ)^12 * slash A.mat z * Delta.J (frac A.mat z))) := by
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
  let S := repSheet hN A
  let v := fun z => S.u * Q N z ^ S.k
  have hv : Tendsto v cusp (𝓝 0) := by
    simpa [v,S.kp.ne'] using ((Q_limit hN).pow S.k).const_mul S.u
  have hn (z) : v z ≠ 0 := mul_ne_zero S.ne (pow_ne_zero _ (Q_ne N z))
  have hs : Expansion cusp (Q N) v :=
    (Expansion.const S.int).mul ((Expansion.parameter (Q_limit hN) (.of_forall (Q_ne N))).pow S.k)
  have hf := (Delta.numerator_series hv hn (Q_ne N) hs).mul (hu S)
  have hi := (hu (idSheet hN)).inv (Delta.unit_limit q_limit) one_ne_zero (by simp)
  apply (((Expansion.const he).mul hf).mul hi).congr'
  filter_upwards [cusp_pos,cleared_slash hN A ((N:ℂ)^12)] with z hz hh
  have hJ := Delta.cleared_J (frac_pos (A.det_pos hN) hz)
  change q (frac A.mat z) * Delta.J (frac A.mat z) = _ at hJ
  rw [S.nome] at hJ
  change _ * (Delta.numerator (S.u * Q N z ^ S.k) * _) * _ = _
  rw [← hJ]
  simp only [cleared,id_eq] at hh ⊢
  linear_combination Delta.J (frac A.mat z) * hh

end
end ZilberPink.Legendre.CM.Node.HeckeTarget

namespace ZilberPink.Legendre.CM.Node.HeckeTarget

open Function Set Filter Polynomial MatrixGroups Delta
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

def targetEquation (N : ℕ) (z : ℂ) : Polynomial ℂ :=
  ∏ A : Rep N, (X - C ((N:ℂ)^12 * slash A.mat z * Delta.J (frac A.mat z)))

theorem targetEquation_monic (N : ℕ) (z : ℂ) : (targetEquation N z).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem targetEquation_degree (N : ℕ) (z : ℂ) :
    (targetEquation N z).natDegree = Fintype.card (Rep N) := by
  rw [targetEquation,natDegree_prod _ _ (fun _ _ => X_sub_C_ne_zero _)]
  simp only [natDegree_X_sub_C,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]

variable (hN : 0 < N)

include hN in
private theorem modular_coeff (k : ℕ) : Modular (fun z => (targetEquation N z).coeff k) := by
  apply modular_of_action
  · intro z hz
    apply prod_coeff (D:=fun f => AnalyticAt ℂ f z) analyticAt_const analyticAt_const
      (fun h h' h'' => h.sub (h'.mul h''))
    intro A
    have hA := A.det_pos hN
    exact (analyticAt_const.mul (analytic_slash hA hz)).mul
      ((modular_J.analytic _ (frac_pos hA hz)).comp (analytic_frac hA hz))
  intro g z hz
  apply congrArg (fun p : Polynomial ℂ => p.coeff k)
  obtain ⟨e,he⟩ := Rep.exists_perm hN g
  rw [targetEquation,targetEquation,
    ←Equiv.prod_comp e (fun A => X - C ((N:ℂ)^12 * slash A.mat z * Delta.J (frac A.mat z)))]
  refine Finset.prod_congr rfl fun A _ => ?_
  obtain ⟨u,hu⟩ := he A
  have hg : 0 < (g : MatZ).det := by rw [g.property]; exact zero_lt_one
  rw [←frac_mul _ hg hz,slash_right _ g hz,hu,modular_J.frac_mul u ((e A).det_pos hN) hz,
    slash_left u ((e A).det_pos hN) hz]

include hN in
/-- The bound on the degree is coefficientwise, independent of
the determinant for each fixed codegree. -/
theorem polynomial_target_coeff (k : ℕ) :
    ∃ p : Polynomial O, p.natDegree ≤ Fintype.card (Rep N) - k ∧
      ∀ z : ℂ, 0 < z.im → aeval (Delta.J z) p = (targetEquation N z).coeff k := by
  let m := Fintype.card (Rep N) - k
  have he : Expansion cusp (Q N) (cleared (Q N) (2*N*m) (fun z => (targetEquation N z).coeff k)) := by
    have h := prod_coeff (D:=Expansion cusp (Q N)) (Expansion.const O.zero_mem) (Expansion.const O.one_mem)
      (fun u v w => u.sub (v.mul w)) (target_expansion hN) Finset.univ k
    apply h.congr'
    refine .of_forall fun z => ?_
    simp only [cleared]
    rw [←scale_prod (fun A : Rep N => (N:ℂ)^12 * slash A.mat z * Delta.J (frac A.mat z))]
    change ((targetEquation N z).scaleRoots (Q N z ^ (2*N))).coeff k = _
    rw [coeff_scaleRoots,targetEquation_degree,←pow_mul,mul_comm]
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
ratio times the target invariant over any integrally closed subring of ℂ. -/
theorem scaled_slash_J_mem (S : Subring ℂ) [IsIntegrallyClosedIn S ℂ]
    {m z : ℂ} (hz : 0 < z.im) (hm : m ∈ S) (hx : m * Delta.J z ∈ S)
    (A : MatZ) (hA : A.det = N) : m * ((N:ℂ)^12 * slash A z * Delta.J (frac A z)) ∈ S := by
  let f := targetEquation N z
  have he : f.eval ((N:ℂ)^12 * slash A z * Delta.J (frac A z)) = 0 := by
    obtain ⟨B,g,hg⟩ := Rep.exists_of_det hN A hA
    unfold f targetEquation
    rw [eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ B)
    rw [eval_sub,eval_X,eval_C,hg,slash_left _ (B.det_pos hN) hz,
      modular_J.frac_mul g (B.det_pos hN) hz,sub_self]
  have hl : f.scaleRoots m ∈ lifts (algebraMap S ℂ) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro k
    obtain ⟨p,hp,hv⟩ := polynomial_target_coeff hN k
    rw [coeff_scaleRoots,show f = targetEquation N z from rfl,targetEquation_degree,←hv z hz]
    exact ⟨⟨_,scaled_coeff_mem S hm hx p hp⟩,rfl⟩
  obtain ⟨p,hp,_,hmonic⟩ := lifts_and_degree_eq_and_monic hl
    ((monic_scaleRoots_iff m).mpr (targetEquation_monic N z))
  refine Subring.isIntegrallyClosedIn_iff.mp inferInstance ⟨p,hmonic,?_⟩
  rw [←eval_map,hp,scaleRoots_eval_mul,he,mul_zero]

end
end ZilberPink.Legendre.CM.Node.HeckeTarget

/-!
## Comparison on the fundamental domain

On this domain the product of the discriminant norm and
the affine size of the invariant is bounded above and away
from zero. The denominator row of any integral matrix with
positive determinant is also bounded away from zero.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget

open Set Filter UpperHalfPlane MatrixGroups
open scoped Topology
noncomputable section

private def size (z : ℂ) : ℝ := max ‖Delta.J z‖ 1
private def reduced (z : ℂ) : ℝ := ‖disc z‖ * size z

private theorem reduced_pos {z : ℂ} (hz : 0 < z.im) : 0 < reduced z :=
  mul_pos (norm_pos_iff.mpr (disc_ne hz)) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))

private theorem reduced_limit : Tendsto reduced cusp (𝓝 1) := by
  have hd : Tendsto (fun z => ‖disc z‖) cusp (𝓝 0) := by
    have hu : Tendsto (fun z => unit (q z)) cusp (𝓝 1) := by
      simpa only [Function.comp_def,unit_zero] using unit_analytic.continuousAt.tendsto.comp q_limit
    have h := q_limit.mul hu
    rw [zero_mul] at h
    have h' : Tendsto disc cusp (𝓝 0) :=
      h.congr' (cusp_pos.mono fun z hz => (disc_eq hz).symm)
    simpa using h'.norm
  have he := disc_mul_J_limit.norm.max hd
  rw [norm_one,max_eq_left zero_le_one] at he
  apply he.congr'
  refine .of_forall fun z => ?_
  change max ‖disc z * Delta.J z‖ ‖disc z‖ = _
  rw [reduced,size,norm_mul,mul_max_of_nonneg _ _ (norm_nonneg _),mul_one]

private theorem reduced_bounds : ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℍ, z ∈ ModularGroup.fd →
    reduced z ≤ C ∧ (reduced z)⁻¹ ≤ C := by
  let F := fun z : ℂ => max (reduced z) (reduced z)⁻¹
  have hf : Tendsto F cusp (𝓝 1) := by
    simpa only [inv_one,max_self] using reduced_limit.max (reduced_limit.inv₀ one_ne_zero)
  have he : ∀ᶠ z in cusp, F z ≤ 2 :=
    (hf.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))).mono fun _ h => h.le
  have ht : Tendsto (fun z : ℍ => (z : ℂ)) atImInfty cusp := tendsto_comap_iff.mpr tendsto_comap
  obtain ⟨Y,hY⟩ := (atImInfty_mem _).mp (ht.eventually he)
  have hc : Continuous (fun z : ℍ => F z) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hd : ContinuousAt reduced (z:ℂ) :=
      (lift_analytic CuspForm.discriminant z.im_pos).continuousAt.norm.mul
        ((Delta.modular_J.analytic z z.im_pos).continuousAt.norm.max continuousAt_const)
    have hk : ContinuousAt F (z:ℂ) := hd.max (hd.inv₀ (reduced_pos z.im_pos).ne')
    exact hk.comp (show ContinuousAt (fun t : ℍ => (t : ℂ)) z by fun_prop)
  obtain ⟨D,hD⟩ := (ModularGroup.isCompact_truncatedFundamentalDomain Y).bddAbove_image hc.continuousOn
  refine ⟨max 2 D,le_trans (by norm_num) (le_max_left ..),fun z hz => ?_⟩
  have hb : F z ≤ max 2 D := by
    rcases le_total Y z.im with h | h
    · exact (hY _ h).trans (le_max_left ..)
    exact (hD ⟨z,⟨hz,h⟩,rfl⟩).trans (le_max_right ..)
  exact max_le_iff.mp hb

private theorem row_bound {A : MatZ} (hA : 0 < A.det) (z : ℍ) (hz : z ∈ ModularGroup.fd) :
    1/2 ≤ ‖row A z 1‖ := by
  by_cases hc : A 1 0 = 0
  · have hd : A 1 1 ≠ 0 := by
      intro he
      simp [Matrix.det_fin_two,hc,he] at hA
    have h : 1 ≤ |(A 1 1:ℝ)| := by exact_mod_cast Int.one_le_abs hd
    simpa [row,hc,Complex.norm_intCast] using (show (1/2:ℝ) ≤ 1 by norm_num).trans h
  have hi : 1/2 ≤ z.im := by nlinarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz,z.im_pos]
  have he := Complex.abs_im_le_norm (row A z 1)
  rw [show (row A z 1).im = (A 1 0:ℝ)*z.im by simp [row],abs_mul,abs_of_pos z.im_pos] at he
  exact hi.trans ((le_mul_of_one_le_left z.im_pos.le
    (show 1 ≤ |(A 1 0:ℝ)| by exact_mod_cast Int.one_le_abs hc)).trans he)

private theorem reduced_representative {z : ℂ} (hz : 0 < z.im) :
    ∃ t : ℍ, t ∈ ModularGroup.fd ∧ Delta.J t = Delta.J z ∧ discSize t = discSize z := by
  let w : ℍ := ⟨z,hz⟩
  obtain ⟨g,hg⟩ := ModularGroup.exists_smul_mem_fd w
  exact ⟨g • w,hg,Delta.modular_J.action g w,by rw [←frac_smul,discSize_action g w.im_pos]⟩

/-- Integral changes of marking preserve the norm of the ratio. -/
private theorem target_bound : ∃ C : ℝ, 0 < C ∧ ∀ (A : MatZ) (z : ℂ), 0 < A.det → 0 < z.im →
    ‖slash A z‖ * size (frac A z) ≤ C * size z := by
  obtain ⟨C,hC,h⟩ := reduced_bounds
  refine ⟨C*2^12*C,by positivity,fun A z hA hz => ?_⟩
  obtain ⟨t,ht,hJ,hD⟩ := reduced_representative hz
  obtain ⟨w,hw,hJ',hD'⟩ := reduced_representative (frac_pos hA hz)
  let N := A.det.toNat
  have hn : A.det = N := (Int.toNat_of_nonneg hA.le).symm
  have hN : 0 < N := Nat.cast_pos.mp (hn ▸ hA)
  have hm : Correspondence N (Delta.J t+768) (Delta.J w+768) := by
    rw [hJ,hJ']
    exact ⟨z,hz,rfl,A,hn,rfl⟩
  obtain ⟨B,hB,he⟩ := (correspondence_iff_frac hN t.im_pos w.im_pos).mp hm
  have hp : 0 < B.det := (hB.trans hn.symm).symm ▸ hA
  have hs : ‖slash A z‖ = ‖slash B t‖ := by
    apply mul_left_cancel₀ (pow_ne_zero 6 (show (A.det:ℝ) ≠ 0 by exact_mod_cast hA.ne'))
    rw [slash_size hA hz,hn,←hB,slash_size hp t.im_pos,he,hD,hD']
  rw [hs,show size z = size t by simp [size,hJ],show size (frac A z) = size w by simp [size,hJ']]
  have hrow : (‖row B t 1‖⁻¹)^12 ≤ (2:ℝ)^12 := by
    have hb := inv_anti₀ (by norm_num : (0:ℝ)<1/2) (row_bound hp t ht)
    exact pow_le_pow_left₀ (by positivity) (by simpa using hb) _
  have hd : 0 < size t := zero_lt_one.trans_le (le_max_right _ _)
  calc
    _ = reduced w * (‖row B t 1‖⁻¹)^12 * (reduced t)⁻¹ * size t := by
      rw [slash,he,norm_div,norm_mul,norm_pow,reduced,reduced]
      field_simp
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul (h w hw).1 hrow (by positivity) (by positivity)) (h t ht).2
        (inv_nonneg.mpr (reduced_pos t.im_pos).le) (by positivity)) hd.le

open Delta

/-- The constant is independent of the number field, determinant and embedding.
No nonquadraticity assumption is needed once the three values lie in the field. -/
theorem target_conjugate_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
      (x y s : K) (A : MatZ) (z : ℂ), 0 < A.det → 0 < z.im →
      (x:ℂ) = J z → (y:ℂ) = J (frac A z) → (s:ℂ) = slash A z → ∀ σ : K →+* ℂ,
        ‖σ s‖ * max ‖σ y‖ 1 ≤ C * max ‖σ x‖ 1 := by
  obtain ⟨C,hC,h⟩ := target_bound
  refine ⟨C,hC,?_⟩
  intro K _ x y s A z hA hz hx hy hs σ
  obtain ⟨τ,hτ⟩ := FrameConjugate.exists_extension K σ
  obtain ⟨u,h₀,h₁,hu⟩ := exists_jInvariant (σ x + 768)
  let w := (Patch.pick u).value u
  have hw : 0 < w.im := (Patch.pick u).positive_value (Patch.covers h₀ h₁)
  have he : σ x = J w := add_right_cancel (hu.symm.trans (J_patch _ (Patch.covers h₀ h₁)).symm)
  obtain ⟨B,hB,hy',hs'⟩ := exists_map_slash (σ:=τ) hA hz hw (by rw [←hx,hτ,he])
  rw [←hτ y,←hτ s,hy,hs,hy',hs',he]
  exact h B w (hB.symm ▸ hA) hw

end
end ZilberPink.Legendre.CM.Node.HeckeTarget

namespace ZilberPink.Legendre.CM.Node.HeckeTarget

open NumberField Precision.LineApprox
noncomputable section

/-- A common nonzero multiplier drops out by the product formula. -/
theorem height_of_local_ratio {K : Type} [Field K] [NumberField K]
    (x y s : K) (hs : s ≠ 0) (G : ℝ) (hG : 1 ≤ G)
    (hi : ∀ σ : K →+* ℂ, ‖σ s‖ * max ‖σ y‖ 1 ≤ G * max ‖σ x‖ 1)
    (hf : ∀ v : FinitePlace K, v s * max (v y) 1 ≤ max (v x) 1) :
    absoluteHeight y ≤ absoluteHeight x + Real.log G := by
  have hi' (w : InfinitePlace K) : w s * max (w y) 1 ≤ G * max (w x) 1 := by
    rw [←w.norm_embedding_eq,←w.norm_embedding_eq,←w.norm_embedding_eq]
    exact hi _
  have he : (∏ w : InfinitePlace K, (w s * max (w y) 1)^w.mult) *
      (∏ᶠ v : FinitePlace K, v s * max (v y) 1) = Height.mulHeight₁ y := by
    simp only [mul_pow,Finset.prod_mul_distrib]
    rw [finprod_mul_distrib (by fun_prop) (by fun_prop),mul_mul_mul_comm,
      NumberField.prod_abs_eq_one hs,one_mul,NumberField.mulHeight₁_eq]
  have hm : Height.mulHeight₁ y ≤ G ^ Module.finrank ℚ K * Height.mulHeight₁ x := by
    rw [←he,NumberField.mulHeight₁_eq,←mul_assoc,←InfinitePlace.sum_mult_eq,
      ←Finset.prod_pow_eq_pow_sum,←Finset.prod_mul_distrib]
    refine mul_le_mul ?_ ?_ (finprod_nonneg fun _ => by positivity)
      (Finset.prod_nonneg fun _ _ => by positivity)
    · apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro w _
      rw [←mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hi' w) _
    exact finprod_le_finprod (by fun_prop) (fun _ => by positivity) (by fun_prop) hf
  have d : (0:ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have h := Real.log_le_log (Height.mulHeight₁_pos y) hm
  rw [Real.log_mul (by positivity) (Height.mulHeight₁_pos x).ne', Real.log_pow,
    ← Height.logHeight₁_eq_log_mulHeight₁, ← Height.logHeight₁_eq_log_mulHeight₁] at h
  unfold absoluteHeight
  rw [div_le_iff₀ d, add_mul, div_mul_cancel₀ _ d.ne']
  linarith only [h]

end
end ZilberPink.Legendre.CM.Node.HeckeTarget

/-!
## Height comparison along a correspondence

The discriminant multiplier is algebraic because it ranges over finitely
many sheets under conjugation over the algebraic numbers. Adjoin it,
apply the product formula, then descend absolute heights.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget

open NumberField Precision.LineApprox
noncomputable section

variable {K : IntermediateField ℚ ℂ} [NumberField K]

private theorem ah_add (x y : K) : absoluteHeight (x+y) ≤ 1 + absoluteHeight x + absoluteHeight y := by
  have hp : (0:ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have h := div_le_div_of_nonneg_right (Height.logHeight₁_add_le x y) hp.le
  rw [NumberField.totalWeight_eq_finrank,add_div,add_div,mul_div_cancel_left₀ _ hp.ne'] at h
  have ht := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  unfold absoluteHeight
  linarith only [h,ht]

private theorem ah_sub (x y : K) : absoluteHeight (x-y) ≤ 1 + absoluteHeight x + absoluteHeight y := by
  simpa only [sub_eq_add_neg,absoluteHeight,Height.logHeight₁_neg] using ah_add x (-y)

private theorem ah_small (n : ℕ) (hn : n ≤ 1024) : absoluteHeight (n:K) ≤ 10 := by
  by_cases hz : n = 0
  · simp [hz,absoluteHeight]
  letI : NeZero n := ⟨hz⟩
  have h := absoluteHeight_map (algebraMap ℚ K) (n:ℚ)
  rw [map_natCast] at h
  rw [h,absoluteHeight,Rat.logHeight₁_natCast,Module.finrank_self,Nat.cast_one,div_one]
  have hp : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hz
  have he : (n:ℝ) ≤ 2^10 := by norm_num; exact_mod_cast hn
  have ht := Real.log_le_log hp he
  rw [Real.log_pow,Nat.cast_ofNat] at ht
  have h₂ := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  linarith only [ht,h₂]

private theorem slash_algebraic {K : IntermediateField ℚ ℂ} [NumberField K] (x : K)
    {A : MatZ} {z : ℂ} {N : ℕ} (hN : 0 < N) (hA : A.det = N)
    (hz : 0 < z.im) (hx : (x:ℂ) = Delta.J z) : IsAlgebraic ℚ (slash A z) := by
  have hp : 0 < A.det := by rw [hA]; exact_mod_cast hN
  apply algebraic_of_finite_orbit
  refine (Set.finite_range (fun C : Rep N => slash C.mat z)).subset ?_
  rintro _ ⟨σ,rfl⟩
  have hσ : σ (Delta.J z) = Delta.J z := by
    rw [← hx]
    exact σ.fix ((Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) x).algHom K.val)
  obtain ⟨B,hB,_,hs⟩ := exists_map_slash (σ:=σ.toRingEquiv) hp hz hz hσ
  obtain ⟨C,g,hg⟩ := Rep.exists_of_det hN B (hB.trans hA)
  rw [hg,slash_left _ (C.det_pos hN) hz] at hs
  exact ⟨C,hs.symm⟩

private theorem target_height_in_field :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x y : K)
      (N : ℕ) (A : MatZ) (z : ℂ), 0 < N → A.det = N → 0 < z.im →
      slash A z ∈ K →
      (x:ℂ) = Delta.J z → (y:ℂ) = Delta.J (frac A z) →
      absoluteHeight y ≤ absoluteHeight x + 12*Real.log N + C := by
  obtain ⟨C,hC,h⟩ := target_conjugate_bound
  refine ⟨Real.log (1+C),Real.log_nonneg (by linarith),?_⟩
  intro K _ x y N A z hN hA hz hn hx hy
  have hp : 0 < A.det := by rw [hA]; exact_mod_cast hN
  let s : K := ⟨slash A z, hn⟩
  let u : K := (N:K)^12 * s
  have hs : s ≠ 0 := by
    intro he
    have he' : slash A z = 0 := congrArg (fun t : K => (t:ℂ)) he
    exact (div_ne_zero (disc_ne (frac_pos hp hz))
      (mul_ne_zero (pow_ne_zero _ (row_ne hp hz)) (disc_ne hz))) he'
  have hu : u ≠ 0 := mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hN.ne')) hs
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  let G := (N:ℝ)^12 * (1+C)
  have hG : 1 ≤ G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN') (by linarith)
  have hi (σ : K →+* ℂ) : ‖σ u‖ * max ‖σ y‖ 1 ≤ G * max ‖σ x‖ 1 := by
    have hb := h K x y s A z hp hz hx hy rfl σ
    simp only [u,map_mul,map_pow,map_natCast,norm_mul,norm_pow,Complex.norm_natCast]
    calc
      _ = (N:ℝ)^12 * (‖σ s‖ * max ‖σ y‖ 1) := by ring
      _ ≤ (N:ℝ)^12 * (C * max ‖σ x‖ 1) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ _ := by unfold G; rw [←mul_assoc];gcongr;linarith
  have hf (v : FinitePlace K) : v u * max (v y) 1 ≤ max (v x) 1 := by
    rw [mul_max_of_nonneg _ _ (apply_nonneg v u),mul_one,←map_mul]
    apply max_le
    · apply finitePlace_le_of_scaling _ v
      intro S _ m hm hmx
      change m * ((N:ℂ)^12 * slash A z * (y:ℂ)) ∈ S
      rw [hy]
      rw [hx] at hmx
      exact scaled_slash_J_mem hN S hz hm hmx A hA
    apply finitePlace_le_of_scaling _ v
    intro S _ m hm hmx
    rw [hx] at hmx
    exact scaled_slash_mem hN S hz hm hmx A hA
  have ht := height_of_local_ratio x y u hu G hG hi hf
  unfold G at ht
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at ht
  simpa only [Nat.cast_ofNat,add_assoc] using ht

/-- The same constant works over every number field and for every positive
Hecke determinant. Adjoining the ratio also covers quadratic periods. -/
theorem target_height :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x y : K)
      (N : ℕ) (A : MatZ) (z : ℂ), 0 < N → A.det = N → 0 < z.im →
      (x:ℂ) = Delta.J z → (y:ℂ) = Delta.J (frac A z) →
      absoluteHeight y ≤ absoluteHeight x + 12*Real.log N + C := by
  obtain ⟨C,hC,h⟩ := target_height_in_field
  refine ⟨C,hC,?_⟩
  intro K _ x y N A z hN hA hz hx hy
  let F := IntermediateField.adjoin ℚ {slash A z}
  have : FiniteDimensional ℚ F :=
    IntermediateField.adjoin.finiteDimensional (slash_algebraic x hN hA hz hx).isIntegral
  let E := K ⊔ F
  have : NumberField E := NumberField.of_module_finite ℚ _
  let j := (IntermediateField.inclusion (show K ≤ E from le_sup_left)).toRingHom
  have hs : slash A z ∈ E := (show F ≤ E from le_sup_right)
    (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
  simpa only [absoluteHeight_map] using h E (j x) (j y) N A z hN hA hz hs hx hy

/-- Version for the usual invariant. -/
theorem invariant_height :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x y : K)
      (N : ℕ) (A : MatZ) (z : ℂ), 0 < N → A.det = N → 0 < z.im →
      (x:ℂ) = Delta.J z + 768 → (y:ℂ) = Delta.J (frac A z) + 768 →
      absoluteHeight y ≤ absoluteHeight x + 12*Real.log N + C := by
  obtain ⟨C,hC,h⟩ := target_height
  refine ⟨C+22, by positivity, ?_⟩
  intro K _ x y N A z hN hA hz hx hy
  have h₁ := h K (x-768) (y-768) N A z hN hA hz
    (show (x:ℂ)-768 = _ by rw [hx,add_sub_cancel_right])
    (show (y:ℂ)-768 = _ by rw [hy,add_sub_cancel_right])
  have h₂ := ah_sub x 768
  have h₃ := ah_add (y - 768) 768
  have h₄ : absoluteHeight (768:K) ≤ 10 := ah_small 768 (by norm_num)
  rw [sub_add_cancel] at h₃
  linarith only [h₁,h₂,h₃,h₄]

/-- Version symmetric in the two classical invariants. -/
theorem invariant_height_difference :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x y : K)
      (N : ℕ), 0 < N → Correspondence N x y →
      |absoluteHeight y - absoluteHeight x| ≤ C + 12*Real.log N := by
  obtain ⟨C,hC,h⟩ := invariant_height
  refine ⟨C,hC,?_⟩
  intro K _ x y N hN hr
  obtain ⟨z,hz,hx,T,hT,hy⟩ := hr
  have hu := h K x y N T z hN hT hz hx.symm hy.symm
  obtain ⟨w,hw,hy',S,hS,hx'⟩ := correspondence_symm hN (show Correspondence N x y from
    ⟨z,hz,hx,T,hT,hy⟩)
  have hv := h K y x N S w hN hS hw hy'.symm hx'.symm
  exact abs_le.mpr ⟨by linarith only [hv],by linarith only [hu]⟩

end
end ZilberPink.Legendre.CM.Node.HeckeTarget

/-!
## The least determinant in terms of the two classical invariants

Lift each invariant to the Legendre parameter by the fixed sextic
equation. The isogeny estimate for the two parameters then bounds the
least determinant polynomially in the field degree and the two heights.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Set Coordinates CM Precision Precision.LineApprox
noncomputable section

private theorem parameter_cost :
    ∃ C : ℕ, ∀ {x : ℂ}, x ∉ twice → ∀ {b : ℕ}, Cost (jInvariant x) b → Cost x (C*(1+b)) := by
  let X := MvPolynomial.X (0 : Fin 2) (R:=ℂ)
  let Y := MvPolynomial.X (1 : Fin 2) (R:=ℂ)
  let q := 256*(1-X+X^2)^3 - Y*(X^2*(1-X)^2)
  obtain ⟨C,hC⟩ := algebraic_fiber_cost (n:=1) {q}
  refine ⟨C,fun {x} hx {b} h => ?_⟩
  let t := fun _ : Fin 1 => jInvariant x
  have ha : IsAlgebraic ℚ x :=
    ModularDescent.algebraic_preimage hx (fun σ => σ.fix (Locus.ArithmeticCost.algebraic h 0))
  have he (z : ℂ) : MvPolynomial.eval (Fin.cons z t) q =
      256*(1-z+z^2)^3 - jInvariant x*(z^2*(1-z)^2) := by
    simp [q,X,Y,t]
  have hz : ∀ p ∈ ({q} : Set _), MvPolynomial.eval (Fin.cons x t) p = 0 := by
    rintro _ rfl
    have h₀ : x ≠ 0 ∧ x ≠ 1 := by simpa [twice] using hx
    rw [he,jInvariant,div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 h₀.1)
      (pow_ne_zero 2 (sub_ne_zero.mpr h₀.2.symm))),sub_self]
  exact (hC h ha hz ⟨0,isAlgebraic_zero,q,mem_singleton _,by rw [he];norm_num⟩).mono
    (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) le_rfl

/-- Algebraicity propagates along a Hecke correspondence. -/
theorem algebraic_of_correspondence {x y : ℂ} (hx : IsAlgebraic ℚ x)
    {n : ℕ} (hn : 0 < n) (he : Correspondence n x y) : IsAlgebraic ℚ y := by
  obtain ⟨u,hu,hu',rfl⟩ := exists_jInvariant x
  obtain ⟨v,hv,hv',rfl⟩ := exists_jInvariant y
  have h₁ : u ∉ twice := by simp [twice,hu,hu']
  have h₂ : v ∉ twice := by simp [twice,hv,hv']
  have hm := (periodMatch_iff_correspondence h₁ h₂).mpr ⟨n,hn,he⟩
  exact invariant_algebraic ((hm.algebraic_iff h₁ h₂).mp
    (ModularDescent.algebraic_preimage h₁ (fun σ => σ.fix hx)))

theorem correspondence_cost :
    ∃ (A : ℝ) (k : ℕ), 1 ≤ A ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x y : K),
      (∃ n, 0 < n ∧ Correspondence n x y) →
      ∃ N, 0 < N ∧ Correspondence N x y ∧
        (N:ℝ) ≤ (A * (Module.finrank ℚ K:ℝ) * (2 + absoluteHeight x + absoluteHeight y))^k := by
  obtain ⟨k,hk⟩ := determinantBound_iff_all.mp determinantBound
  obtain ⟨C,hC⟩ := parameter_cost
  let D := 2 + (Module.finrank ℚ Gaussian.field:ℝ)
  have hD : 1 ≤ D := by unfold D; linarith [Nat.cast_nonneg (α:=ℝ) (Module.finrank ℚ Gaussian.field)]
  let A := ((C:ℝ)+1)*(D+1)
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le (by simp) (by linarith)
  refine ⟨A,k,hA,?_⟩
  intro K _ x y he
  obtain ⟨u,hu,hu',huJ⟩ := exists_jInvariant (x:ℂ)
  obtain ⟨v,hv,hv',hvJ⟩ := exists_jInvariant (y:ℂ)
  have h₁ : u ∉ twice := by simp [twice,hu,hu']
  have h₂ : v ∉ twice := by simp [twice,hv,hv']
  have hm := (periodMatch_iff_correspondence h₁ h₂).mpr (by rwa [huJ,hvJ])
  obtain ⟨hp,hq⟩ := matchIndex_spec h₁ h₂ hm
  rw [huJ,hvJ] at hq
  refine ⟨matchIndex u v,hp,hq,?_⟩
  let L := parameterCost x + parameterCost y
  have hx := one_le_parameterCost x
  have hy := one_le_parameterCost y
  have hL : 2 ≤ L := by unfold L; linarith only [hx,hy]
  let b := ⌈D*L⌉₊
  have hb : D*L ≤ (b:ℝ) := Nat.le_ceil _
  have hb' : 2 ≤ b := by
    exact_mod_cast hL.trans ((le_mul_of_one_le_left (by positivity) hD).trans hb)
  let c := (C+1)*(1+b)
  have hc : 2 ≤ c := by unfold c; nlinarith
  have hh (w : K) (z : ℂ) (hz : z ∉ twice) (hw : jInvariant z = w) (hl : parameterCost w ≤ L) :
      Cost z c := by
    have hw' : Cost (jInvariant z) b := hw.symm ▸ (cost_of_field (algebraMap K ℂ) w
      ((mul_le_mul_of_nonneg_left hl (by positivity)).trans hb))
    exact (hC hz hw').mono (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have hN := hk hc h₁ h₂ (hh x u h₁ huJ (le_add_of_nonneg_right (by positivity)))
    (hh y v h₂ hvJ (le_add_of_nonneg_left (by positivity)))
  have hB : 1+(b:ℝ) ≤ (D+1)*L := by
    have hr : (b:ℝ) ≤ D*L+1 := (Nat.ceil_lt_add_one (by positivity)).le
    linarith only [hr,hL]
  have hbound : (c:ℝ) ≤ A * (Module.finrank ℚ K:ℝ) * (2 + absoluteHeight x + absoluteHeight y) := calc
    _ = ((C:ℝ)+1)*(1+b) := by simp [c]
    _ ≤ ((C:ℝ)+1)*((D+1)*L) := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := by unfold A L;rw [parameterCost_eq,parameterCost_eq]; ring
  exact (show (matchIndex u v:ℝ) ≤ (c:ℝ)^k by exact_mod_cast hN).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hbound _)

end
end ZilberPink.Legendre.IsogenyHeight

namespace ZilberPink.Legendre.IsogenyHeight

open Precision.LineApprox
noncomputable section

/-- A bound logarithmic in the determinant combines with a determinant
bound polynomial in the two heights. Absorb the logarithm of the target
height using the tangent line to the logarithm at a fixed point. -/
theorem absorb_target_height {A C : ℝ} (hA : 1 ≤ A) (hC : 0 ≤ C) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ d u v N : ℝ, 1 ≤ d → 0 ≤ u → 0 ≤ v → 0 < N →
      N ≤ (A*d*(2+u+v))^k → v ≤ u + 12*Real.log N + C →
      v ≤ M*(1 + u + Real.log d) := by
  let t := 12*(k:ℝ)
  let B := 2*(t+1)
  have ht : 0 ≤ t := by unfold t; positivity
  have hb : 1 ≤ B := by unfold B; linarith
  have hp : 0 < B := zero_lt_one.trans_le hb
  let P := C+t*(Real.log A+Real.log B)+1
  have hP : 0 ≤ P := by
    have := Real.log_nonneg hA
    have := Real.log_nonneg hb
    unfold P
    positivity
  let M := 2*P+2*t+3
  have hm : 0 ≤ M := by unfold M; positivity
  refine ⟨M,hm,fun d u v N hd hu hv hN h₁ h₂ => ?_⟩
  have hT : 0 < 2+u+v := by positivity
  have hn := Real.log_le_log hN h₁
  rw [Real.log_pow,Real.log_mul (by positivity) hT.ne',
    Real.log_mul (by positivity) (by positivity)] at hn
  have he := Real.log_le_sub_one_of_pos (div_pos hT hp)
  rw [Real.log_div hT.ne' hp.ne'] at he
  have hh : t*Real.log (2+u+v) ≤ t*Real.log B+(2+u+v)/2 := calc
    _ ≤ t*(Real.log B+(2+u+v)/B) := mul_le_mul_of_nonneg_left (by linarith only [he]) ht
    _ ≤ _ := by
      rw [mul_add,←mul_div_assoc]
      apply add_le_add_right
      apply (div_le_iff₀ hp).mpr
      unfold B
      linarith only [hT]
  have hb' : v ≤ 2*P + 3*u + 2*t*Real.log d := by
    unfold P t
    unfold t at hh
    linarith only [h₂,hn,hh]
  have h0 : 2*P ≤ M := by unfold M; linarith only [ht]
  have h1 : 3 ≤ M := by unfold M; linarith only [ht,hP]
  have h2 : 2*t ≤ M := by unfold M; linarith only [hP]
  linarith only [hb',h0,mul_le_mul_of_nonneg_right h1 hu,
    mul_le_mul_of_nonneg_right h2 (Real.log_nonneg hd)]

end
end ZilberPink.Legendre.IsogenyHeight

namespace ZilberPink.IncidenceCount

open Legendre Legendre.CM Legendre.IsogenyHeight Precision.LineApprox
noncomputable section

/-- Uniform comparison for moving pairs, using the least admissible determinant. -/
theorem related_height_difference :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x y : K),
      relatedJ x y → |absoluteHeight y - absoluteHeight x| ≤
        C*(1 + Real.log (Module.finrank ℚ K) + Real.log (2+absoluteHeight x+absoluteHeight y)) := by
  obtain ⟨B,hB,h⟩ := Node.HeckeTarget.invariant_height_difference
  obtain ⟨A,k,hA,hk⟩ := correspondence_cost
  let C := B+12*(k:ℝ)*(1+Real.log A)
  have hlog := Real.log_nonneg hA
  have hc : 12*(k:ℝ) ≤ C := by
    unfold C
    linarith only [hB,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hlog]
  refine ⟨C,by unfold C;positivity,?_⟩
  intro K _ x y hr
  obtain ⟨N,hN,hxy,hn⟩ := hk K x y hr
  have hd : (1:ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K))
  have ht : 1 ≤ 2+absoluteHeight x+absoluteHeight y := by
    have hx : 0 ≤ absoluteHeight x := by unfold absoluteHeight;positivity
    have hy : 0 ≤ absoluteHeight y := by unfold absoluteHeight;positivity
    linarith
  have hv := Real.log_le_log (Nat.cast_pos.mpr hN) hn
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at hv
  have h₁ := mul_le_mul_of_nonneg_right hc (Real.log_nonneg hd)
  have h₂ := mul_le_mul_of_nonneg_right hc (Real.log_nonneg ht)
  have h₃ : B + 12*(k:ℝ)*Real.log A ≤ C := by unfold C;linarith [Nat.cast_nonneg (α:=ℝ) k]
  exact (h K x y N hN hxy).trans (by linarith only [hv,h₁,h₂,h₃])

/-- The logarithmic height of a related invariant grows at most linearly
in the source height and the logarithm of the joint field degree. -/
theorem related_height_field :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x y : K),
      relatedJ x y → absoluteHeight y ≤ M*(1+absoluteHeight x+Real.log (Module.finrank ℚ K)) := by
  obtain ⟨C,hC,h⟩ := Node.HeckeTarget.invariant_height
  obtain ⟨A,k,hA,hk⟩ := correspondence_cost
  obtain ⟨M,hM,hb⟩ := absorb_target_height hA hC k
  refine ⟨M,hM,?_⟩
  intro K _ x y hr
  obtain ⟨N,hN,⟨z,hz,hx,T,hT,hy⟩,hn⟩ := hk K x y hr
  have hj := h K x y N T z hN hT hz hx.symm hy.symm
  have hd : (1:ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K))
  exact hb _ _ _ _ hd (by unfold absoluteHeight; positivity) (by unfold absoluteHeight; positivity)
    (Nat.cast_pos.mpr hN) hn hj

/-- The fixed source need not belong to the parameter field. -/
theorem fixed_related_height_field {x : ℂ} (hx : IsAlgebraic ℚ x) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (y : K),
      relatedJ x y → absoluteHeight y ≤ A*(1+Real.log (Module.finrank ℚ K)) := by
  let F := IntermediateField.adjoin ℚ {x}
  have : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  have : NumberField F := NumberField.of_module_finite ℚ F
  let u : F := ⟨x,IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  have h₁ : (1:ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=F))
  let D := 1+absoluteHeight u+Real.log (Module.finrank ℚ F)
  have hD : 1 ≤ D := by
    have hh : 0 ≤ absoluteHeight u := by unfold absoluteHeight; positivity
    unfold D
    linarith [Real.log_nonneg h₁]
  obtain ⟨M,hM,hb⟩ := related_height_field
  refine ⟨M*D,by positivity,?_⟩
  intro K _ y hr
  let E := F ⊔ K
  have : NumberField E := NumberField.of_module_finite ℚ _
  let i := (IntermediateField.inclusion (show F ≤ E from le_sup_left)).toRingHom
  let j := (IntermediateField.inclusion (show K ≤ E from le_sup_right)).toRingHom
  have ht := hb E (i u) (j y) hr
  rw [absoluteHeight_map,absoluteHeight_map] at ht
  have h₂ : (1:ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K))
  have h₃ : (0:ℝ) < Module.finrank ℚ E := Nat.cast_pos.mpr Module.finrank_pos
  have hl : Real.log (Module.finrank ℚ E) ≤
      Real.log (Module.finrank ℚ F)+Real.log (Module.finrank ℚ K) := by
    rw [←Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log h₃ (by exact_mod_cast IntermediateField.finrank_sup_le F K)
  rw [mul_assoc]
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ hM)
  have hg := le_mul_of_one_le_left (Real.log_nonneg h₂) hD
  unfold D at hg ⊢
  linarith only [hl,hg]

end
end ZilberPink.IncidenceCount

namespace ZilberPink.IncidenceCount

open Legendre.IsogenyHeight ConjugateCount
noncomputable section

/-- Absolute logarithmic heights on the orbit of any algebraic invariant
are at most logarithmic in the degree of the individual target. -/
theorem fixed_related_log_height {x : ℂ} (hx : IsAlgebraic ℚ x) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ y : ℂ, relatedJ x y → IsAlgebraic ℚ y ∧
      HeightAtMost (minpoly ℚ y) (A*(1+Real.log (minpoly ℚ y).natDegree)) := by
  obtain ⟨A,hA,h⟩ := fixed_related_height_field hx
  refine ⟨A,hA,fun y hy => ?_⟩
  have ha : IsAlgebraic ℚ y := by
    obtain ⟨n,hn,hr⟩ := hy
    exact algebraic_of_correspondence hx hn hr
  let K := IntermediateField.adjoin ℚ {y}
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional ha.isIntegral
  have : NumberField K := NumberField.of_module_finite ℚ K
  let t : K := ⟨y,IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  refine ⟨ha,K,inferInstance,inferInstance,t,?_,?_⟩
  · rw [Polynomial.IsRoot,Polynomial.eval_map,←Polynomial.aeval_def]
    exact K.val.injective ((Polynomial.aeval_algHom_apply K.val t _).symm.trans
      ((minpoly.aeval ℚ y).trans (map_zero _).symm))
  rw [← IntermediateField.adjoin.finrank ha.isIntegral]
  exact h K t hy

/-- Polynomial form for the degree and height counting results. -/
theorem fixed_related_height {x : ℂ} (hx : IsAlgebraic ℚ x) :
    ∃ (A : ℝ) (k : ℕ), ∀ y : ℂ, relatedJ x y → IsAlgebraic ℚ y ∧
      HeightAtMost (minpoly ℚ y) (A*((minpoly ℚ y).natDegree:ℝ)^k) := by
  obtain ⟨A,hA,h⟩ := fixed_related_log_height hx
  refine ⟨A,1,fun y hy => ?_⟩
  obtain ⟨ha,K,hK,hN,t,ht,hh⟩ := h y hy
  refine ⟨ha,K,hK,hN,t,ht,hh.trans (mul_le_mul_of_nonneg_left ?_ hA)⟩
  have hp : (0:ℝ) < (minpoly ℚ y).natDegree :=
    Nat.cast_pos.mpr (minpoly.natDegree_pos ha.isIntegral)
  rw [pow_one]
  linarith only [Real.log_le_sub_one_of_pos hp]

end
end ZilberPink.IncidenceCount
