import ZilberPink.CommonPole.PolynomialGraphs
import ZilberPink.CommonPole.Transport
import ZilberPink.ComparisonMovingRank
import ZilberPink.CorrespondenceRankGerm
import ZilberPink.IsogenyHeightClass
import ZilberPink.NFMonodromy
import ZilberPink.TransvectionIrreducible

/-! A nonconstant polynomial modular invariant gives a loop
moving the chosen period, even over an elliptic fixed point. -/

namespace ZilberPink.IncidenceCount.PeriodCharts

open Legendre Coordinates AffineLine PlaneVariation Filter Set
open scoped Topology
noncomputable section

variable {E : Finset ℂ} {x : Space E} {P : Polynomial ℤ}

theorem exists_moved {den : ℤ} (hden : den ≠ 0) (A : UpperCharts (model E)) (hd : 0 < P.natDegree)
    (he : ∀ i y, y ∈ A.patch i → Delta.J (A.value i y)+768 = modularValue den (coord y) P) :
    ∃ γ : Path ((model E).point x) ((model E).point x),
      act (A.variation.transportChange γ).l (A.value x x) ≠ A.value x x := by
  have hn : ¬ (model E).Near x (fun y => A.value x y = A.value x x) := by
    intro h
    have hv := A.openPatch x x (A.covers x)
    let F := P.map (algebraMap ℤ ℂ)
    let c := (Delta.J (A.value x x) + 768)*(den:ℂ)
    have hh : ∀ᶠ t in 𝓝 (coord x), F.eval t = (Polynomial.C c).eval t := by
      filter_upwards [(line_curve E).near (coord_notMem x) (by rw [line_coord];exact h),
        (line_curve E).near (coord_notMem x) (by rw [line_coord];exact hv),
        E.finite_toSet.isClosed.isOpen_compl.eventually_mem (coord_notMem x)] with t ht ht' hE
      have hh := he x (line E t) ht'
      rw [coord_line hE,ht,modularValue,eq_div_iff (Int.cast_ne_zero.mpr hden)] at hh
      simpa only [F,Polynomial.eval_map,Polynomial.eval_C,Polynomial.aeval_def] using hh.symm
    have e := Polynomial.eq_of_infinite_eval_eq F (Polynomial.C c) (infinite_of_mem_nhds (coord x) hh)
    have hh := congrArg Polynomial.natDegree e
    rw [show F = _ from rfl,Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      Polynomial.natDegree_C] at hh
    omega
  obtain ⟨L⟩ := (smooth E).2.exists_local_plot x
  have hi := A.variation.irreducible_two_of_period (smooth E) x (period_pos_of_nonconstant A L hn)
  by_contra! h
  let τ := A.value x x
  let v : Vec 2 := ![τ,1]
  let U := Submodule.span ℂ {v}
  have hu : Module.finrank ℂ U = 1 := finrank_span_singleton (show v ≠ 0 by
    intro e;have := congrFun e 1;simp [v] at this)
  have he : U = ⊥ ∨ U = ⊤ := by
    apply hi
    intro g w hw
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
    subst g
    let T := A.variation.transportChange γ
    have hT : T ∈ Legendre.Modular.level :=
      ⟨A.variation.transportChange_integral γ,A.variation.transportChange_isometry γ⟩
    have ht : lin T.l τ 0 = τ * lin T.l τ 1 :=
      (div_eq_iff (nonzero_lin hT (A.pos x x (A.covers x)))).mp (h γ)
    have hv : T.l.mulVec v = lin T.l τ 1 • v := by
      funext i
      fin_cases i <;> simp [v,lin,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at ht ⊢
      rw [ht,mul_comm]
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
    change T.l.mulVec (a • v) ∈ U
    rw [Matrix.mulVec_smul,hv,smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  rcases he with he|he <;> rw [he] at hu <;> simp at hu

end
end ZilberPink.IncidenceCount.PeriodCharts

/-!
# Varying one elliptic period by conjugation

At a point with full orbit dimension the point group supplies an
independent unipotent fixing the first slope. Conjugating a loop
that moves that slope varies the first period alone. Normality
keeps the conjugates in algebraic monodromy.
-/

namespace ZilberPink.IncidenceCount.PeriodCharts

open Legendre Coordinates AffineLine Factors PlaneVariation Function Set Filter NormedSpace
open scoped Topology MatrixGroups Matrix.Norms.Frobenius
noncomputable section

variable {n r : ℕ} {z w : ℂ}

private def nil (z : ℂ) : Mat 2 := !![z,-z^2;1,-z]

private theorem nil_square (z : ℂ) : nil z * nil z = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nil,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

private theorem projected_exp (P : MTQuotient r 2) {X : Mat r}
    (hx : P.Respects X) (hn : P.l X * P.l X = 0) : P.l (exp X) = 1 + P.l X := by
  have hp (k : ℕ) : P.l (X^k) = P.l X ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',P.l_mul hx,ih,pow_succ']
  have h := P.l.toContinuousLinearMap.hasSum (exp_series_hasSum_exp' (𝕂:=ℂ) X)
  change HasSum (fun k : ℕ => P.l ((k.factorial:ℂ)⁻¹ • X^k)) (P.l (exp X)) at h
  simp only [map_smul,hp] at h
  rw [←h.tsum_eq,tsum_eq_sum (s:=Finset.range 2)]
  · simp [Finset.sum_range_succ]
  intro k hk
  rw [pow_eq_zero_of_le (le_of_not_gt (mt Finset.mem_range.mpr hk)) (by rw [pow_two,hn]),smul_zero]

private theorem free_upper {a : Fin r → ℤ} {H : Mat r} {u : Fin (n+1) → ℂ}
    (D : Decomposition a H u) (h₀ : ¬UpperCharts.QuadraticSlope (u 0))
    (hd : ∀ i ≠ 0, ¬Related (u i) (u 0)) :
    ∀ t : ℂ, ∃ G ∈ pointGroup 1 a H, ∀ i, (D.q i).l G = if i = 0 then 1+t • nil (u i) else 1 := by
  let R := rational_pointGroup 1 a H D.basis
  obtain ⟨B,hB,e₀,e₁⟩ := D.isolate_traceless h₀ (nil (u 0)) (by simp [nil,Matrix.trace_fin_two])
  have eb (i) : (D.q i).l B = if i=0 then nil (u i) else 0 := by
    split
    · subst i; exact e₀
    exact e₁ _ (hd _ ‹_›)
  intro t
  have ht := D.J.smul_mem t hB
  refine ⟨exp (t • B),R.exp_mem ht,fun i => ?_⟩
  have hn : (D.q i).l (t • B) * (D.q i).l (t • B) = 0 := by
    rw [map_smul,eb,Matrix.smul_mul,Matrix.mul_smul]
    split <;> simp [nil_square]
  rw [projected_exp _ ((D.compatible i).respects_lie D.basis ht) hn,map_smul,eb]
  split <;> simp

private theorem shear (z w t : ℂ) :
    lin (1+t • nil z) w 1 = 1+t*(w-z) ∧ lin (1+t • nil z) w 0 = z*(1+t*(w-z))+(w-z) := by
  constructor <;> simp [lin,nil] <;> ring

private theorem shear_inv (z t : ℂ) : (1+t • nil z)⁻¹ = 1+(-t) • nil z := by
  apply Matrix.inv_eq_right_inv
  rw [add_mul,mul_add,mul_add,one_mul,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,nil_square]
  simp

private theorem stretch {T : Mat 2} (hT : lin T z 1 ≠ 0) (hm : act T z ≠ z) (hw : w ≠ z) :
    ∃ t : ℂ, let G := 1+t • nil z
      lin (G*T*G⁻¹) z 1 ≠ 0 ∧ act (G*T*G⁻¹) z = w := by
  let u := act T z
  let t := 1/(w-z) - 1/(u-z)
  let G := 1+t • nil z
  have hz : lin G⁻¹ z 1 ≠ 0 := by rw [shear_inv,(shear ..).1];simp
  have he : act G⁻¹ z = z := by rw [shear_inv,act,(shear ..).1,(shear ..).2];simp
  have hv : 1+t*(u-z) = (u-z)/(w-z) := by
    unfold t; field_simp [sub_ne_zero.mpr hw,sub_ne_zero.mpr (show u ≠ z from hm)];ring
  have h : lin G u 1 ≠ 0 := by
    rw [(shear ..).1,hv]; exact div_ne_zero (sub_ne_zero.mpr hm) (sub_ne_zero.mpr hw)
  have e : act G u = w := by
    apply (div_eq_iff h).mpr
    rw [(shear ..).1,(shear ..).2,hv]
    field_simp [sub_ne_zero.mpr hw];ring
  refine ⟨t,?_,?_⟩
  · rw [lin_mul _ hz,he,lin_mul _ hT]
    exact mul_ne_zero (mul_ne_zero h hT) hz
  rw [act_mul _ hz,he,act_mul _ hT,e]

variable {E : Finset ℂ} {x : Space E}

theorem vary_first (U : Fin (n+1) → UpperCharts (model E))
    (h₀ : ¬UpperCharts.QuadraticSlope ((U 0).value x x))
    (hd : ∀ i ≠ 0, ¬Related ((U i).value x x) ((U 0).value x x))
    (γ : Path ((model E).point x) ((model E).point x))
    (hm : act ((U 0).variation.transportChange γ).l ((U 0).value x x) ≠ (U 0).value x x)
    (p : MvPolynomial (Fin (n+1)) ℂ)
    (he : ∀ᶠ w in 𝓝 (coord x), MvPolynomial.eval (fun i => (U i).value x (line E w)) p = 0)
    (hw : w ≠ (U 0).value x x) :
    MvPolynomial.eval (Fin.cons w (fun i =>
      act ((U i.succ).variation.transportChange γ).l ((U i.succ).value x x))) p = 0 := by
  let V := (system U).V
  let u := fun i => (U i).value x x
  let T := (V.transportChange γ).l
  let B := fun i => ((U i).variation.transportChange γ).l
  obtain ⟨D,hD⟩ := projects U x
  have hT : T ∈ V.algebraicMonodromy x := mem_matrixClosure _ ⟨γ,rfl⟩
  have eq (i) : (D.q i).l T = B i := (D.q i).l_eq (hD i γ)
  have hn (i) : lin (B i) (u i) 1 ≠ 0 := nonzero_lin ((U i).monodromy_le_level x ⟨γ,rfl⟩) (D.pos i)
  obtain ⟨t,h₁,h₂⟩ := stretch (hn 0) hm hw
  obtain ⟨G,hG,hg⟩ := free_upper D h₀ hd t
  have hG' : G ∈ V.markedGroup x x := by
    change G ∈ pointGroup (system U).V.weight _ _
    rwa [(system U).weight]
  have hnorm := V.point_normalizes_monodromy ((model E).fixedPart (smooth E)) x hG'
  let S := G*T*G⁻¹
  have hs : S ∈ V.algebraicMonodromy x := hnorm.2 T hT
  have eq' (i) : (D.q i).l S = (D.q i).l G * B i * ((D.q i).l G)⁻¹ := by
    have h := (D.compatible i).respects_pointGroup D.basis hG
    have h' : (D.q i).Respects T := by rw [MTQuotient.Respects,eq];exact hD i γ
    unfold S
    rw [(D.q i).l_mul (h.mul h'),(D.q i).l_mul h,(D.q i).l_inv h hnorm.1,eq]
  have e₀ : (D.q 0).l S = (1+t • nil (u 0))*B 0*(1+t • nil (u 0))⁻¹ := by rw [eq',hg,if_pos rfl]
  have ei (i : Fin n) : (D.q i.succ).l S = B i.succ := by
    rw [eq',hg,if_neg (Fin.succ_ne_zero _),one_mul,inv_one,mul_one]
  have h₃ := germ_orbit U p D hD he hs (by
    intro i;induction i using Fin.cases with
    | zero => rwa [e₀]
    | succ i => rw [ei];exact hn _)
  convert h₃ using 1
  congr 2
  funext i
  induction i using Fin.cases with
  | zero => simpa only [Fin.cons_zero,e₀] using h₂.symm
  | succ i => rw [Fin.cons_succ,ei]

end
end ZilberPink.IncidenceCount.PeriodCharts

/-!
# Generic periods of distinct weighted polynomial coordinates

A fixed match has finite fibers along the parameter line. Rational
coefficients make the fiber stable under all automorphisms over the
algebraic numbers, hence it contains only algebraic parameters.
-/

namespace ZilberPink.IncidenceCount.PeriodCharts

open Legendre Coordinates AffineLine Factors PlaneVariation Function Set Filter Polynomial
open scoped Topology
noncomputable section

variable {den : ℤ} {z w t : ℂ} {n d : ℕ} {P Q : WeightedPoly d}

private theorem finite_fiber (hden : den ≠ 0) (P : WeightedPoly d) (c : ℂ) :
    {t : ℂ | P.value den t = c}.Finite := by
  simpa only [WeightedPoly.eval_mapped] using ModularValuation.finite_poly_fiber (P.mapped_pos hden) c

theorem transcendental_value (hden : den ≠ 0) (ht : Transcendental ℚ t) (P : WeightedPoly d) :
    Transcendental ℚ (P.value den t) := by
  intro h
  apply ht
  apply algebraic_of_finite_orbit
  apply (finite_fiber hden P (P.value den t)).subset
  rintro _ ⟨σ,rfl⟩
  exact (weighted_aut σ.toRingEquiv t P).symm.trans (σ.fix h)

private theorem regular_value (hden : den ≠ 0) (ht : Transcendental ℚ t) (P : WeightedPoly d) :
    P.value den t ≠ 0 ∧ P.value den t ≠ 1728 := by
  have h := transcendental_value hden ht P
  exact ⟨fun e => h (e.symm ▸ isAlgebraic_zero),fun e => h
    (e.symm ▸ (show IsIntegral ℚ (1728:ℂ) from (integralClosure ℚ ℂ).natCast_mem 1728).isAlgebraic)⟩

theorem generic_period (hden : den ≠ 0) (ht : Transcendental ℚ t)
    (hz : 0 < z.im) (he : Delta.J z + 768 = P.value den t) : ¬UpperCharts.QuadraticSlope z :=
  fun h => transcendental_value hden ht P (he ▸ IsogenyHeight.quadratic_j_algebraic hz h)

theorem unrelated_periods (hden : den ≠ 0) (ht : Transcendental ℚ t) (hne : P ≠ Q)
    (hz : 0 < z.im) (hw : 0 < w.im) (e₁ : Delta.J z + 768 = P.value den t)
    (e₂ : Delta.J w + 768 = Q.value den t) : ¬Related z w := by
  intro h
  obtain ⟨_,N,hN,_,A,hA,hh⟩ := IsogenyHeight.exists_boundedMatch hz hw h
  have he := (CM.correspondence_iff_matches hN hz hw).mpr ⟨A,hA,hh⟩
  rw [e₁,e₂] at he
  apply ht
  apply algebraic_of_finite_orbit
  apply (finite_weighted_fixed hden hne hN).subset
  rintro _ ⟨σ,rfl⟩
  change CM.Correspondence N (P.value den (σ.toRingEquiv t)) (Q.value den (σ.toRingEquiv t))
  simpa only [weighted_aut] using he.map hN σ.toRingEquiv

theorem analytic_poly (P : Polynomial ℤ) (t : ℂ) : AnalyticAt ℂ (fun v => aeval v P) t := by
  induction P using Polynomial.induction_on' with
  | add p q h g => simpa only [map_add] using h.fun_add g
  | monomial n c =>
    simp only [←C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X]
    exact analyticAt_const.mul (analyticAt_id.pow n)

theorem analytic_weighted (den : ℤ) (P : WeightedPoly d) (t : ℂ) :
    AnalyticAt ℂ (fun v => P.value den v) t := (analytic_poly P.p t).div_const

theorem choose_charts (hden : den ≠ 0) (a : Fin n → WeightedPoly d) (ht : Transcendental ℚ t)
    {u : Fin n → ℂ} (hu : ∀ i, 0 < (u i).im ∧ Delta.J (u i)+768 = (a i).value den t) :
    ∃ (E : Finset ℂ) (x : Space E) (U : Fin n → UpperCharts (model E)), coord x = t ∧
      (∀ i, (U i).value x x = u i) ∧
      (∀ i m y, y ∈ (U i).patch m → Delta.J ((U i).value m y)+768 = (a i).value den (coord y)) := by
  classical
  have h := finite_iUnion fun i => (finite_fiber hden (a i) 0).union (finite_fiber hden (a i) 1728)
  let E := h.toFinset
  have ht' : t ∉ E := by
    intro e
    obtain ⟨i,he | he⟩ := mem_iUnion.mp (h.mem_toFinset.mp e)
    · exact (regular_value hden ht (a i)).1 he
    exact (regular_value hden ht (a i)).2 he
  let x := AffineLine.of t ht'
  have hb (i) (v) (hv : v ∉ E) : (a i).value den v ≠ 0 ∧ (a i).value den v ≠ 1728 :=
    not_or.mp fun k => hv (h.mem_toFinset.mpr (mem_iUnion.mpr ⟨i,k⟩))
  choose U hU he using fun i => exists_charts (x:=x) (analytic_weighted den (a i)) (hb i) (hu i).1 (hu i).2
  exact ⟨E,x,U,rfl,hU,he⟩

/-- Outside the two branch values, every nearby solution near the
marked lift belongs to the chosen analytic sheet. -/
theorem unique_branch (hden : den ≠ 0) {E : Finset ℂ} (x : Space E) (U : UpperCharts (model E))
    (he : ∀ i y, y ∈ U.patch i → Delta.J (U.value i y)+768 = P.value den (coord y))
    (ht : Transcendental ℚ (coord x)) :
    ∀ᶠ v : ℂ × ℂ in 𝓝 (coord x,U.value x x),
      Delta.J v.2 + 768 = P.value den v.1 → v.2 = U.value x (line E v.1) := by
  have hv := he x x (U.covers x)
  have hp := U.pos x x (U.covers x)
  obtain ⟨h₀,h₁⟩ := regular_value hden ht P
  obtain ⟨g,hg⟩ : ∃ g : ℂ → ℂ, ∀ᶠ u in 𝓝 (U.value x x), g (Delta.J u) = u :=
    ⟨_,(Delta.modular_J.analytic _ hp).hasStrictDerivAt.eventually_left_inverse
      (Legendre.Modular.deriv_J_ne hp (hv.trans_ne h₀) (hv.trans_ne h₁))⟩
  have ha := (analytic_value U x (U.covers x)).continuousAt.tendsto
  simp only [comp_apply,line_coord] at ha
  have he' : ∀ᶠ t in 𝓝 (coord x), Delta.J (U.value x (line E t))+768 = P.value den t := by
    filter_upwards [(line_curve E).near (coord_notMem x) (by rw [line_coord];exact U.openPatch x x (U.covers x)),
      E.finite_toSet.isClosed.isOpen_compl.eventually_mem (coord_notMem x)] with t ht hn
    rw [he x _ ht,coord_line hn]
  filter_upwards [continuous_snd.continuousAt.eventually hg,continuous_fst.continuousAt.eventually (ha.eventually hg),
    continuous_fst.continuousAt.eventually he'] with y h₁ h₂ h₃ h₄
  exact h₁.symm.trans ((congrArg g (add_right_cancel (h₄.trans h₃.symm))).trans h₂)

end
end ZilberPink.IncidenceCount.PeriodCharts

/-!
# Independence of periods for weighted polynomial families

Away from algebraic parameters, a relation in the lifts either
isolates the tuple locally or persists as a germ. In the latter
case algebraic monodromy varies the first period independently,
forcing a relation in the remaining lifts. The isolated tuples
are countable by second countability.
-/

namespace ZilberPink.IncidenceCount.PeriodCharts

open Legendre Coordinates AffineLine Factors PlaneVariation Function Set Filter MvPolynomial
open scoped Topology MatrixGroups
noncomputable section

variable {n d : ℕ} {den : ℤ}

def exceptional (den : ℤ) (a : Fin n → WeightedPoly d) (p : MvPolynomial (Fin n) ℂ) : Set ℂ :=
  {t | ∃ u : Fin n → ℂ, (∀ i, 0 < (u i).im ∧ Delta.J (u i)+768 = (a i).value den t) ∧ eval u p = 0}

private theorem drop_first (hden : den ≠ 0) {a : Fin (n+1) → WeightedPoly d}
    (ha : Injective a)
    {E : Finset ℂ} (x : Space E) (U : Fin (n+1) → UpperCharts (model E))
    (hU : ∀ i m y, y ∈ (U i).patch m → Delta.J ((U i).value m y)+768 = (a i).value den (coord y))
    (ht : Transcendental ℚ (coord x)) {p : MvPolynomial (Fin (n+1)) ℂ}
    (he : ∀ᶠ w in 𝓝 (coord x), eval (fun i => (U i).value x (line E w)) p = 0) :
    coord x ∈ exceptional den (Fin.tail a) (finSuccEquiv ℂ n p).leadingCoeff := by
  let u := fun i => (U i).value x x
  have hu (i) : 0 < (u i).im := (U i).pos x x ((U i).covers x)
  have hj (i) : Delta.J (u i)+768 = (a i).value den (coord x) := hU i x x ((U i).covers x)
  have h₀ := generic_period hden ht (hu 0) (hj 0)
  have hh (i) (hi : i ≠ 0) : ¬Related (u i) (u 0) :=
    unrelated_periods hden ht (ha.ne hi) (hu i) (hu 0) (hj i) (hj 0)
  obtain ⟨γ,hγ⟩ := exists_moved (pow_ne_zero (a 0).m hden) (U 0) (x:=x) (a 0).degree_pos (hU 0)
  let v := fun i : Fin n => act ((U i.succ).variation.transportChange γ).l (u i.succ)
  have hv (i) : 0 < (v i).im ∧ Delta.J (v i)+768 = (a i.succ).value den (coord x) := by
    obtain ⟨g,hg⟩ := (Legendre.Modular.mem_level_iff _).mp ((U i.succ).monodromy_le_level x ⟨γ,rfl⟩)
    have h : v i = CM.frac g (u i.succ) := by unfold v;rw [hg];rfl
    rw [h,Delta.modular_J.frac g (hu _)]
    exact ⟨CM.frac_pos (by rw [g.property];norm_num) (hu _),hj _⟩
  let q := finSuccEquiv ℂ n p
  have hp : q.map (eval v) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (finite_singleton (u 0)).infinite_compl.mono
    intro w hw
    exact (eval_eq_eval_mv_eval' _ _ _).symm.trans (vary_first U h₀ hh γ hγ p he hw)
  refine ⟨v,hv,?_⟩
  simpa only [Polynomial.coeff_map,Polynomial.coeff_natDegree,Polynomial.coeff_zero] using
    congrArg (fun r : Polynomial ℂ => r.coeff q.natDegree) hp

/-- Countability includes all possible choices of lifts. -/
theorem countable_exceptional (hden : den ≠ 0) (a : Fin n → WeightedPoly d)
    (ha : Injective a)
    (p : MvPolynomial (Fin n) ℂ) (hp : p ≠ 0) : (exceptional den a p).Countable := by
  classical
  induction n with
  | zero =>
    apply countable_empty.mono
    rintro t ⟨u,_,he⟩
    exact (hp (MvPolynomial.funext fun v => by rw [Subsingleton.elim v u,he,map_zero])).elim
  | succ n ih =>
    let q := (finSuccEquiv ℂ n p).leadingCoeff
    have hq : q ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by simpa using hp)
    let W := exceptional den (Fin.tail a) q
    have hW : W.Countable := ih (Fin.tail a) (ha.comp (Fin.succ_injective _)) q hq
    let B := {v : ℂ × (Fin (n+1) → ℂ) | Transcendental ℚ v.1 ∧ v.1 ∉ W ∧
      (∀ i, 0 < (v.2 i).im ∧ Delta.J (v.2 i)+768 = (a i).value den v.1) ∧ eval v.2 p = 0}
    have hb : IsDiscrete B := by
      apply isDiscrete_iff_forall_exists_isOpen.mpr
      rintro ⟨t,u⟩ htu
      obtain ⟨ht,hw,hu,hp'⟩ := htu
      obtain ⟨E,x,U,rfl,hx,hU⟩ := choose_charts hden a ht hu
      let f := fun w => eval (fun i => (U i).value x (line E w)) p
      have hf : AnalyticAt ℂ f (coord x) :=
        AnalyticAt.aeval_mvPolynomial (fun i => analytic_value (U i) x ((U i).covers x)) p
      have hne : ¬ ∀ᶠ w in 𝓝 (coord x), f w = 0 :=
        fun h => hw (drop_first hden ha x U hU ht h)
      have hi := eventually_nhdsWithin_iff.mp (hf.eventually_eq_zero_or_eventually_ne_zero.resolve_left hne)
      have hv (i) : ∀ᶠ v in 𝓝 (coord x,u), v ∈ B → v.2 i = (U i).value x (line E v.1) := by
        have h := unique_branch hden x (U i) (hU i) ht
        rw [hx] at h
        have hc : Continuous (fun v : ℂ × (Fin (n+1) → ℂ) => (v.1,v.2 i)) := by fun_prop
        filter_upwards [hc.continuousAt.eventually h] with v hv hB
        exact hv (hB.2.2.1 i).2
      have hl : ∀ᶠ v in 𝓝 (coord x,u), v ∈ B → v = (coord x,u) := by
        filter_upwards [eventually_all.mpr hv,continuous_fst.continuousAt.eventually hi] with v hv he hB
        have eq : v.2 = fun i => (U i).value x (line E v.1) := funext fun i => hv i hB
        have e : v.1 = coord x := by
          by_contra! h
          exact he h (show f v.1 = 0 by unfold f;rw [←eq];exact hB.2.2.2)
        exact Prod.ext e (by rw [eq,e,line_coord];exact funext hx)
      obtain ⟨V,hV,ho,hm⟩ := mem_nhds_iff.mp hl
      exact ⟨V,ho,Subset.antisymm (fun _ h => hV h.1 h.2) (singleton_subset_iff.mpr ⟨hm,ht,hw,hu,hp'⟩)⟩
    have hc := (HereditarilyLindelofSpace.isLindelof B).countable_of_isDiscrete hb
    apply ((Algebraic.countable ℚ ℂ).union (hW.union (hc.image Prod.fst))).mono
    rintro t ⟨u,hu,he⟩
    by_cases ht : IsAlgebraic ℚ t
    · exact Or.inl ht
    by_cases hw : t ∈ W
    · exact Or.inr (Or.inl hw)
    exact Or.inr (Or.inr ⟨(t,u),⟨ht,hw,hu,he⟩,rfl⟩)

/-- The parameter can ramify and the chosen lifts need not be continuous. -/
theorem relation_germ (hden : den ≠ 0) {a : Fin n → WeightedPoly d} (ha : Injective a)
    {t : ℂ → ℂ} {z : ℂ → Fin n → ℂ} {s : ℂ} (ht : AnalyticAt ℂ t s)
    (hn : ¬ ∀ᶠ w in 𝓝 s, t w = t s)
    (hz : ∀ᶠ w in 𝓝 s, ∀ i, 0 < (z w i).im ∧ Delta.J (z w i)+768 = (a i).value den (t w))
    {p : MvPolynomial (Fin n) ℂ} (he : ∀ᶠ w in 𝓝 s, eval (z w) p = 0) : p = 0 := by
  by_contra hp
  have hc := countable_exceptional hden a ha p hp
  have hh : exceptional den a p ∈ 𝓝 (t s) := ht.eventually_constant_or_nhds_le_map_nhds.resolve_left hn
    ((hz.and he).mono fun w hw => ⟨z w,hw⟩)
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp (hc.dense_compl ℂ (t s)) _ hh
  exact hy' hy

end
end ZilberPink.IncidenceCount.PeriodCharts
