import Mathlib.Algebra.Polynomial.Reverse
import ZilberPink.CommonPole.Arithmetic
import ZilberPink.CommonPole.Curves
import ZilberPink.HeckeLiftDetect
import ZilberPink.HeckeSurfaceInvariants

/-!
# A polynomial graph cannot contain a nontrivial Hecke sheet

Order the two polynomials by degree. The first then grows at
most linearly in the second. On a diagonal sheet of index n > 1
the first has pole order n and the second has pole order one.
-/

namespace ZilberPink.IncidenceCount

open Legendre CM CM.HeckeDegree Polynomial Set Filter
open scoped Topology
noncomputable section

private theorem norm_domination (p q : Polynomial ℂ) (hq : q ≠ 0) (hd : p.natDegree ≤ q.natDegree) :
    ∃ B C : ℝ, ∀ t, ‖p.eval t‖ ≤ B + C*‖q.eval t‖ := by
  let r := reflect q.natDegree p
  have hv : 0 < ‖q.reverse.eval 0‖ := by
    rw [←coeff_zero_eq_eval_zero,coeff_zero_reverse]
    exact norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hq)
  let C := (‖r.eval 0‖+1)/‖q.reverse.eval 0‖
  have hc : 0 ≤ C := by unfold C; positivity
  have hl : ‖r.eval 0‖ < C * ‖q.reverse.eval 0‖ := by
    unfold C
    rw [div_mul_cancel₀ _ hv.ne']
    exact lt_add_one _
  have ht : ∀ᶠ t : ℂ in cocompact ℂ, ‖p.eval t‖ ≤ C * ‖q.eval t‖ := by
    have he : ∀ᶠ u : ℂ in 𝓝 0, ‖r.eval u‖ < C * ‖q.reverse.eval u‖ :=
      r.continuous.norm.continuousAt.eventually_lt (continuous_const.mul q.reverse.continuous.norm).continuousAt hl
    have hi : Tendsto (fun t : ℂ => t⁻¹) (cocompact ℂ) (𝓝 0) :=
      Metric.cobounded_eq_cocompact (α:=ℂ) ▸ tendsto_inv₀_cobounded
    filter_upwards [hi.eventually he,(isCompact_singleton (x:=(0:ℂ))).compl_mem_cocompact] with t ht hn
    letI := invertibleOfNonzero (show t ≠ 0 from hn)
    have hp := eval₂_reflect_mul_pow (RingHom.id ℂ) t _ p hd
    have hq' := eval₂_reverse_mul_pow (RingHom.id ℂ) t q
    simp only [invOf_eq_inv,eval₂_id] at hp hq'
    rw [←hp,←hq',norm_mul,norm_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)
  obtain ⟨K,hK,he⟩ := mem_cocompact.mp ht
  obtain ⟨B,hB⟩ := hK.bddAbove_image p.continuous.norm.continuousOn
  refine ⟨max 0 B,C,fun t => ?_⟩
  by_cases h : t ∈ K
  · exact ((hB ⟨t,h,rfl⟩).trans (le_max_right ..)).trans (le_add_of_nonneg_right (mul_nonneg hc (norm_nonneg _)))
  exact (he h).trans (le_add_of_nonneg_left (le_max_left ..))

private theorem sheet_limit {N : ℕ} (hN : 0 < N) :
    Tendsto (fun z : ℂ => (Q 1 z ^ 2) ^ N * (Delta.J ((N:ℂ)*z) + 768)) cusp (𝓝 1) := by
  have he (z : ℂ) : Delta.nome ((N:ℂ)*z) = 1 * Q 1 z ^ N := by
    rw [Delta.nome,Q,one_mul,← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have ht := (Delta.term_comp (N:=1) (by decide) hN (u:=1) one_ne_zero O.one_mem (by simp)
    (fun _ hz => d_pos hN hz) he).limit
  have hu := ((Q_limit (N:=1) (by decide)).pow (2*N)).mul_const (768 : ℂ)
  simpa [cleared,zero_pow (show 2*N ≠ 0 by omega),mul_add,pow_mul] using ht.add hu

private theorem sheet_growth {n : ℕ} (hn : 1 < n) (B C : ℝ) :
    ¬ ∀ z : ℂ, 0 < z.im → ‖sheet n z 0‖ ≤ B + C * ‖sheet n z 1‖ := by
  intro h
  let r := fun z => Q 1 z ^ 2
  have hr : Tendsto r cusp (𝓝 0) := by simpa [r] using (Q_limit (N:=1) (by decide)).pow 2
  have hp : Tendsto (fun z => ‖r z^n * sheet n z 0‖) cusp (𝓝 1) := by
    simpa [sheet,r] using (sheet_limit (by omega : 0 < n)).norm
  have hq : Tendsto (fun z => r z * sheet n z 1) cusp (𝓝 1) := by
    simpa [sheet,r] using sheet_limit (by decide : 0 < 1)
  have hu : Tendsto (fun z => ‖r z^n‖ * B + C * ‖r z^(n-1) * (r z * sheet n z 1)‖) cusp (𝓝 0) := by
    simpa only [zero_pow (by omega : n ≠ 0),zero_pow (by omega : n-1 ≠ 0),norm_zero,zero_mul,mul_zero,add_zero]
      using ((hr.pow n).norm.mul_const B).add (((hr.pow (n-1)).mul hq).norm.const_mul C)
  apply not_le.mpr (by norm_num : (0:ℝ) < 1)
  apply le_of_tendsto_of_tendsto hp hu
  filter_upwards [cusp_pos] with z hz
  rw [←mul_assoc (r z ^ (n-1)),←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n),norm_mul,norm_mul]
  linarith only [mul_le_mul_of_nonneg_left (h z hz) (norm_nonneg (r z^n))]

private theorem countable_sheet {p q : Polynomial ℂ} (hq : q ≠ 0) (hd : p.natDegree ≤ q.natDegree)
    {n : ℕ} (hn : 1 < n) :
    {z : ℂ | 0 < z.im ∧ ∃ t, sheet n z = ![p.eval t,q.eval t]}.Countable := by
  by_contra h
  obtain ⟨B,C,hB⟩ := norm_domination p q hq hd
  apply sheet_growth hn B C
  intro z hz
  let f : Fin 2 → Polynomial ℂ := ![p,q]
  have he : ∃ t, ∀ i, sheet n z i = (f i).eval t := by
    apply ModularValuation.exists_parameter
    intro g hg
    let F := fun w => MvPolynomial.eval (sheet n w) g
    have ha : AnalyticOnNhd ℂ F {w | 0 < w.im} := fun w hw => AnalyticAt.aeval_mvPolynomial
      (analyticAt_pi_iff.mp (DisjointCusp.sheet_analytic (by omega : 0 < n) hw)) g
    by_contra hh
    have hu := HeckeLift.analytic_count (convex_halfSpace_im_gt 0).isPreconnected ha (fun h => hh (h z hz))
    apply h
    apply hu.mono
    rintro w ⟨hw,t,ht⟩
    have hv : (aeval t).comp (MvPolynomial.aeval f) = MvPolynomial.aeval (sheet n w) := by
      ext i
      rw [ht]
      fin_cases i <;> simp [f]
    refine ⟨?_,hw⟩
    change MvPolynomial.aeval (sheet n w) g = 0
    rw [←hv,AlgHom.comp_apply,hg,map_zero]
  obtain ⟨t,ht⟩ := he
  rw [ht 0,ht 1]
  exact hB t

private theorem countable_ordered {p q : Polynomial ℂ} (hq : 0 < q.natDegree)
    (hd : p.natDegree ≤ q.natDegree) (hne : p ≠ q) :
    {t : ℂ | ∃ n, 0 < n ∧ Correspondence n (p.eval t) (q.eval t)}.Countable := by
  have hh : {t | p.eval t = q.eval t}.Finite := by
    by_contra h
    exact hne (eq_of_infinite_eval_eq _ _ h)
  have ha (n : ℕ) (hn : 1 < n) := (countable_sheet (ne_zero_of_natDegree_gt hq) hd hn).biUnion
    (fun z _ => (ModularValuation.finite_poly_fiber hq (sheet n z 1)).countable)
  apply (hh.countable.union ((to_countable {n : ℕ | 1 < n}).biUnion ha)).mono
  rintro t ⟨n,hn,h⟩
  obtain ⟨m,hm,_,z,hz,he⟩ := sheet_of_correspondence hn h
  by_cases h₁ : m = 1
  · left
    have h := congrFun he 0
    have h' := congrFun he 1
    simp [sheet,h₁] at h h'
    exact h.symm.trans h'
  exact Or.inr (mem_iUnion₂.mpr ⟨m,show 1 < m by omega,
    mem_iUnion₂.mpr ⟨z,⟨hz,t,he⟩,(congrFun he 1).symm⟩⟩)

theorem countable_polynomial_matches {p q : Polynomial ℂ} (hp : 0 < p.natDegree)
    (hq : 0 < q.natDegree) (hne : p ≠ q) :
    {t : ℂ | ∃ n, 0 < n ∧ Correspondence n (p.eval t) (q.eval t)}.Countable := by
  rcases le_total p.natDegree q.natDegree with h|h
  · exact countable_ordered hq h hne
  apply (countable_ordered hp h hne.symm).mono
  rintro t ⟨n,hn,he⟩
  exact ⟨n,hn,Node.correspondence_symm hn he⟩

/-- Distinct nonconstant complex polynomials meet a fixed
positive-determinant correspondence at finitely many parameters. -/
theorem finite_polynomial_fixed {p q : Polynomial ℂ} (hp : 0 < p.natDegree)
    (hq : 0 < q.natDegree) (hne : p ≠ q) {N : ℕ} (hn : 0 < N) :
    {t : ℂ | Correspondence N (p.eval t) (q.eval t)}.Finite := by
  obtain ⟨H,hH⟩ := exists_correspondence_equation hn
  let F := H.eval₂ (compRingHom p) q
  have he (t : ℂ) : Correspondence N (p.eval t) (q.eval t) ↔ F.eval t = 0 := by
    have hc : (evalRingHom t).comp (compRingHom p) = evalRingHom (p.eval t) :=
      RingHom.ext fun _ => eval_comp
    rw [hH]
    unfold F AtInfinity.value
    change _ ↔ evalRingHom t (H.eval₂ _ _) = 0
    rw [hom_eval₂,hc]
    rfl
  by_contra h
  change {t : ℂ | Correspondence N (p.eval t) (q.eval t)}.Infinite at h
  have hz : F = 0 := eq_of_infinite_eval_eq _ _ (h.mono (fun t ht => by simpa using (he t).mp ht))
  obtain ⟨t,ht⟩ := ((countable_polynomial_matches hp hq hne).dense_compl ℂ).nonempty
  exact ht ⟨N,hn,(he t).mpr (by simp [hz])⟩

open Coordinates Factors ModularValuation TriangleCusp ModelObj

private theorem countable_cm {f : Polynomial ℂ} (hf : 0 < f.natDegree) :
    {t | f.eval t ∈ Andre.singular}.Countable := by
  have hc : Andre.singular.Countable := by rw [Andre.singular_eq]; exact countable_exceptional.image _
  exact (hc.biUnion (fun y _ => (ModularValuation.finite_poly_fiber hf y).countable)).mono
    (fun t ht => mem_iUnion₂.mpr ⟨f.eval t,ht,rfl⟩)

/-- On each positive-dimensional lifted curve almost every parameter
has a lift, and outside a countable set every lift has full rank. -/
private theorem finite_cm_lift (f : Fin 2 → Polynomial ℂ) (hf : ∀ i, 0 < (f i).natDegree)
    (hm : {t | ∃ n, 0 < n ∧ Correspondence n ((f 0).eval t) ((f 1).eval t)}.Countable) :
    {x ∈ polynomialCurve f | ∀ i, values (origin.slot line 2) x i ∈ exceptional}.Finite := by
  letI := (power 2).M.noetherian
  letI := (power 2).M.t1
  have hc := polynomialCurve_closed f
  have hY (Y : Subvariety (power 2).X) (h : Y ∈ maximalMembers (inside (polynomialCurve f))) :
      {x ∈ (Y : Set (power 2).X) | ∀ i, values (origin.slot line 2) x i ∈ exceptional}.Finite := by
    by_cases hd : 0 < sdim Y
    swap
    · obtain ⟨x,hx⟩ := Y.isIrreducible.nonempty
      have he : point x = Y := by
        by_contra hn
        exact hd ((Int.natCast_nonneg _).trans_lt (sdim_strictMono (power 2).smooth.1
          (lt_of_le_of_ne (show point x ≤ Y from singleton_subset_iff.mpr hx) hn)))
      rw [←he]
      exact (finite_singleton x).subset fun _ h => h.1
    obtain ⟨hd,hf'⟩ := polynomialCurve_cofinite h.1 hd
    have hb := (hf'.countable.union (countable_iUnion (fun i => countable_cm (hf i)))).union hm
    obtain ⟨t,ht⟩ := (hb.dense_compl ℂ).nonempty
    obtain ⟨x,hx,he⟩ := not_not.mp (fun hn => ht (.inl (.inl hn)))
    let u := values (origin.slot line 2) x
    have hu (i) : u i ∉ exceptional := by
      intro hh
      apply ht
      refine .inl (.inr (mem_iUnion.mpr ⟨i,?_⟩))
      change (f i).eval t ∈ Andre.singular
      rw [←he i,Andre.singular_eq]
      exact mem_image_of_mem _ hh
    have hz (i) : u i ∉ twice := AffineLine.coord_notMem _
    have hr : 2 ≤ (parameterClasses u).ncard := by
      by_contra hn
      have hp := (ncard_le_one (toFinite (parameterClasses u))).mp (by omega)
      have hmatch := (same_class_iff (periods u) 0 1).mp (hp _ ⟨0,hu 0,rfl⟩ _ ⟨1,hu 1,rfl⟩)
      apply ht
      right
      change ∃ n, 0 < n ∧ Correspondence n ((f 0).eval t) ((f 1).eval t)
      rw [←he 0,←he 1]
      exact (IsogenyHeight.periodMatch_iff_correspondence (hz 0) (hz 1)).mp hmatch
    have hh := ((joint 2).V.domain_isGreatest Y).2 (show (joint 2).V.pointOrbitRank x ∈ _ from ⟨x,hx,rfl⟩)
    rw [rank_ordinary] at hh
    exact (DisjointCusp.ordinary_decomposition 2).finite_cm_on_curve (origin.slot_regular line 2)
      hd.le ((Int.ofNat_le.mpr hr).trans hh)
  apply ((finite_maximalMembers_inside hc).biUnion hY).subset
  rintro x ⟨hx,he⟩
  obtain ⟨Y,hY,hx⟩ := exists_maximal_inside hc (show point x ∈ inside _ from singleton_subset_iff.mpr hx)
  exact mem_iUnion₂.mpr ⟨Y,hY,hx rfl,he⟩

theorem finite_polynomial_cm {p q : Polynomial ℂ} (hp : 0 < p.natDegree)
    (hq : 0 < q.natDegree) (hne : p ≠ q) :
    {t : ℂ | p.eval t ∈ Andre.singular ∧ q.eval t ∈ Andre.singular}.Finite := by
  let f : Fin 2 → Polynomial ℂ := ![p,q]
  have hf (i) : 0 < (f i).natDegree := by
    fin_cases i
    · exact hp
    exact hq
  have h := finite_cm_lift f hf (countable_polynomial_matches hp hq hne)
  apply (h.biUnion (fun x _ => ModularValuation.finite_poly_fiber (hf 0) (js (origin.slot line 2) x 0))).subset
  rintro t ⟨h₀,h₁⟩
  have ht (i) : (f i).eval t ∈ Andre.singular := by
    fin_cases i
    · exact h₀
    exact h₁
  obtain ⟨x,hx⟩ := HeckeExcess.surjective_invariants 2 (fun i => (f i).eval t)
  refine mem_iUnion₂.mpr ⟨x,⟨⟨t,congrFun hx⟩,fun i => ?_⟩,(congrFun hx 0).symm⟩
  let u := values (origin.slot line 2) x i
  have hu : u ≠ 0 ∧ u ≠ 1 := by simpa [twice] using AffineLine.coord_notMem (origin.slot line 2 i x)
  obtain ⟨z,⟨hz,hq⟩,hv⟩ := ht i
  exact (exceptional_iff_singular_modulus hu.1 hu.2).mpr ⟨z,hz,hq,(congrFun hx i).trans hv.symm⟩

end
end ZilberPink.IncidenceCount

/-! Fixed correspondences and simultaneous CM on weighted polynomial pairs. -/

namespace ZilberPink.Legendre.WeightedPoly

open Polynomial
variable {d : ℕ} {den : ℤ}

theorem mapped_degree (P : WeightedPoly d) (h : den ≠ 0) :
    (P.mapped den).natDegree = P.p.natDegree := by
  rw [mapped,natDegree_mul_C (inv_ne_zero (Int.cast_ne_zero.mpr (pow_ne_zero _ h)))]
  exact natDegree_map_eq_of_injective Int.cast_injective _

theorem mapped_pos (P : WeightedPoly d) (h : den ≠ 0) : 0 < (P.mapped den).natDegree := by
  rw [mapped_degree _ h]; exact P.degree_pos

theorem mapped_injective (h : den ≠ 0) :
    Function.Injective (fun P : WeightedPoly d => P.mapped den) := by
  intro P Q he
  change P.mapped den = Q.mapped den at he
  have hd := congrArg natDegree he
  rw [mapped_degree _ h,mapped_degree _ h,P.degree,Q.degree] at hd
  have hm := Nat.mul_left_cancel (Nat.succ_pos d) hd
  rw [mapped,mapped,hm] at he
  have hn : C (((den^Q.m:ℤ):ℂ)⁻¹) ≠ 0 := by simp [h]
  exact p_injective (map_injective (algebraMap ℤ ℂ) Int.cast_injective (mul_right_cancel₀ hn he))

end ZilberPink.Legendre.WeightedPoly

namespace ZilberPink.IncidenceCount

open Legendre
variable {d : ℕ} {P Q : WeightedPoly d} {den : ℤ} (hden : den ≠ 0) (hne : P ≠ Q)
include hden hne

theorem finite_weighted_fixed {N : ℕ} (hn : 0 < N) :
    {t : ℂ | CM.Correspondence N (P.value den t) (Q.value den t)}.Finite := by
  simpa only [WeightedPoly.eval_mapped] using
    finite_polynomial_fixed (P.mapped_pos hden) (Q.mapped_pos hden) ((WeightedPoly.mapped_injective hden).ne hne) hn

theorem finite_weighted_equal : {t : ℂ | P.value den t = Q.value den t}.Finite := by
  by_contra h
  apply (WeightedPoly.mapped_injective hden).ne hne
  apply Polynomial.eq_of_infinite_eval_eq
  simpa only [Set.Infinite,WeightedPoly.eval_mapped] using h

theorem finite_weighted_cm : {t : ℂ | P.value den t ∈ Andre.singular ∧ Q.value den t ∈ Andre.singular}.Finite := by
  simpa only [WeightedPoly.eval_mapped] using
    finite_polynomial_cm (P.mapped_pos hden) (Q.mapped_pos hden) ((WeightedPoly.mapped_injective hden).ne hne)

end ZilberPink.IncidenceCount
