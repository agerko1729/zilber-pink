import ZilberPink.ModularCurves.Matches
import ZilberPink.ModularCurves.RationalHeight
import ZilberPink.CycloComponents
import Mathlib.Algebra.Polynomial.Lifts

/-!
# Height gaps from distinct degrees

A parameter producing an algebraic value of a nonconstant reduced
algebraic fraction is algebraic. No bound on the degree of the
parameter is needed. Absolute heights may be computed on any
common extension containing it.
-/

namespace ZilberPink.IncidenceCount

open Coordinates Precision.LineApprox Set Polynomial
noncomputable section

theorem nonzero_pencil {K : Type} [Field K] {P R : Polynomial K}
    (h : IsCoprime P R) (hd : 0 < max P.natDegree R.natDegree) (x : K) :
    P - C x * R ≠ 0 := by
  intro he
  have hh := sub_eq_zero.mp he
  have hu := h.symm.isUnit_of_dvd (show R ∣ P by rw [hh]; exact dvd_mul_left _ _)
  have hr := natDegree_eq_zero_of_isUnit hu
  have hp : P.natDegree = 0 := by
    rw [hh]
    exact Nat.eq_zero_of_le_zero ((natDegree_C_mul_le _ _).trans_eq hr)
  rw [hp,hr,max_self] at hd
  exact lt_irrefl _ hd

structure InvariantRatio where
  num : Polynomial ℂ
  den : Polynomial ℂ
  num_alg : ∀ i, IsAlgebraic ℚ (num.coeff i)
  den_alg : ∀ i, IsAlgebraic ℚ (den.coeff i)
  coprime : IsCoprime num den

namespace InvariantRatio

def degree (f : InvariantRatio) := max f.num.natDegree f.den.natDegree

def value (f : InvariantRatio) (t x : ℂ) : Prop :=
  f.den.eval t ≠ 0 ∧ x = f.num.eval t / f.den.eval t

private theorem eval_act (σ : ArithmeticAut) (p : Polynomial ℂ)
    (h : ∀ i, IsAlgebraic ℚ (p.coeff i)) (t : ℂ) : p.eval (σ t) = σ (p.eval t) := by
  simp only [Polynomial.eval_eq_sum_range,map_sum,map_mul,map_pow,σ.fix (h _)]

theorem algebraic_parameter {f : InvariantRatio} (hn : 0 < f.degree) {x t : ℂ}
    (hx : IsAlgebraic ℚ x) (h : f.value t x) : IsAlgebraic ℚ t := by
  let p := f.num - C x * f.den
  have hp : p ≠ 0 := nonzero_pencil f.coprime hn x
  apply algebraic_of_finite_orbit
  apply (Polynomial.finite_setOf_isRoot hp).subset
  rintro _ ⟨σ,rfl⟩
  change p.eval (σ t) = 0
  rw [show p = f.num - C x * f.den from rfl,eval_sub,eval_mul,eval_C,
    eval_act σ _ f.num_alg t,eval_act σ _ f.den_alg t,←σ.fix hx,←map_mul,←map_sub]
  rw [←(eq_div_iff h.1).mp h.2,sub_self,map_zero]

private theorem slopes {n m : ℕ} (hne : n ≠ m) {u v t A B : ℝ} (ht : 0 ≤ t)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : |u - n*t| ≤ A) (hv : |v - m*t| ≤ B) :
    u+v ≤ ((n:ℝ)+m+1)*(1+A+B)*(1+|v-u|) := by
  have he := abs_le.mp hu
  have hf := abs_le.mp hv
  have h₁ : t ≤ |v-u| + A + B := by
    rcases lt_or_gt_of_ne hne with h|h
    · have hh : (n:ℝ)+1 ≤ m := by exact_mod_cast h
      linarith only [mul_le_mul_of_nonneg_right hh ht,he.2,hf.1,le_abs_self (v-u)]
    have hh : (m:ℝ)+1 ≤ n := by exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_right hh ht,hf.2,he.1,neg_le_abs (v-u)]
  have ht' := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (n:ℝ)+m by positivity)
  have h₂ : |v-u| + A + B ≤ (1+A+B)*(1+|v-u|) := by
    nlinarith only [mul_nonneg (add_nonneg hA hB) (abs_nonneg (v-u))]
  nlinarith only [he.2,hf.2,ht',abs_nonneg (v-u),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (n:ℝ)+m+1 by positivity)]

private theorem estimate (f : InvariantRatio) :
  ∃ A : ℝ, 0 ≤ A ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (t u : K),
    f.value t u → |absoluteHeight u - (f.degree:ℝ)*absoluteHeight t| ≤ A := by
  obtain ⟨C,hC,h⟩ := rational_height f.num f.den f.num_alg f.den_alg f.coprime
  exact ⟨C,hC,fun K _ t u he => h K t u he.1 he.2⟩

theorem gap {f g : InvariantRatio} (hdeg : f.degree ≠ g.degree) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t x y : ℂ), f.value t x → g.value t y →
      IsAlgebraic ℚ x → IsAlgebraic ℚ y → HeightGap C x y := by
  obtain ⟨A,hA,hf⟩ := f.estimate
  obtain ⟨B,hB,hg⟩ := g.estimate
  refine ⟨((f.degree:ℝ)+g.degree+1)*(1+A+B),by positivity,fun t x y hx hy hx' hy' K _ u v hu hv => ?_⟩
  have ht : IsAlgebraic ℚ t := by
    by_cases hd : 0 < f.degree
    · exact algebraic_parameter hd hx' hx
    exact algebraic_parameter (by omega) hy' hy
  let E := IntermediateField.adjoin ℚ {t}
  have : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional ht.isIntegral
  let F := K ⊔ E
  have : NumberField F := NumberField.of_module_finite ℚ F
  let i := (IntermediateField.inclusion (show K ≤ F from le_sup_left)).toRingHom
  let z : F := ⟨t,(show E ≤ F from le_sup_right) (IntermediateField.subset_adjoin ℚ _ (mem_singleton _))⟩
  have hf' := hf F z (i u) (hu.symm ▸ hx)
  have hg' := hg F z (i v) (hv.symm ▸ hy)
  rw [absoluteHeight_map] at hf' hg'
  exact slopes hdeg (by unfold absoluteHeight;positivity) hA hB hf' hg'

end InvariantRatio
end
end ZilberPink.IncidenceCount

/-!
# Algebraic specialization of a complex rational parametrization

An algebraic specialization of its finite coefficient tuple
preserves *all* equations with algebraic coefficients, hence
all resultants describing simultaneous algebraic values. Choose
the specialization close enough to retain the degrees and the
Bézout identities. This argument is independent of the size of
the coefficients in the original parametrization.
-/

namespace ZilberPink.IncidenceCount.RatioDescent

open Set Filter Coordinates Polynomial Specialization
open scoped Topology
noncomputable section

abbrev Ring (n : ℕ) := MvPolynomial (Fin n) (algebraicClosure ℚ ℂ)
abbrev Poly (n : ℕ) := Polynomial (Ring n)
variable {n : ℕ} {u v : Vec n}

abbrev atTuple (u : Vec n) (p : Poly n) := p.map (Specialization.value u)

private theorem same (h : Specialization.Specializes u v) {p q : Poly n} (he : atTuple u p = atTuple u q) :
    atTuple v p = atTuple v q := by
  ext i
  have hz := congrArg (fun f : Polynomial ℂ => f.coeff i) he
  simp only [atTuple,coeff_map] at hz ⊢
  apply sub_eq_zero.mp
  rw [←map_sub]
  apply h
  change Specialization.value u _ = 0
  rw [map_sub,hz,sub_self]

theorem degree_le (h : Specialization.Specializes u v) (p : Poly n) :
    (atTuple v p).natDegree ≤ (atTuple u p).natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [atTuple,coeff_map]
  apply h
  change Specialization.value u _ = 0
  rw [←coeff_map]
  exact coeff_eq_zero_of_natDegree_lt hi

private theorem lift_family {I : Type} [Fintype I] (p : I → Polynomial ℂ) :
    ∃ (n : ℕ) (u : Vec n) (f : I → Poly n), ∀ i, atTuple u (f i) = p i := by
  let J := Σ i : I, Fin ((p i).natDegree+1)
  let e := Fintype.equivFin J
  let c := fun j : J => (p j.1).coeff j.2.val
  let u := c ∘ e.symm
  have he (i : I) : ∃ f, atTuple u f = p i := by
    apply (mem_lifts _).mp
    apply (lifts_iff_coeff_lifts _).mpr
    intro j
    by_cases hj : j < (p i).natDegree+1
    · let k : J := ⟨i,⟨j,hj⟩⟩
      refine ⟨MvPolynomial.X (e k),?_⟩
      simp only [Specialization.value,MvPolynomial.eval₂Hom_X',u,Function.comp_apply,e.symm_apply_apply]
      rfl
    exact ⟨0,(map_zero _).trans (coeff_eq_zero_of_natDegree_lt (by omega)).symm⟩
  choose f hf using he
  exact ⟨_,u,f,hf⟩

theorem family {I : Type} [Fintype I] (p : I → Polynomial ℂ) :
    ∃ (n : ℕ) (u v : Vec n) (f : I → Poly n), Specialization.Specializes u v ∧
      (∀ i, IsAlgebraic ℚ (v i)) ∧ (∀ i, atTuple u (f i) = p i) ∧
      ∀ i, (atTuple v (f i)).natDegree = (p i).natDegree := by
  obtain ⟨n,u,f,h⟩ := lift_family p
  have he (i : I) : ∀ᶠ v in 𝓝 u, (p i).natDegree ≤ (atTuple v (f i)).natDegree := by
    by_cases hi : p i = 0
    · simp [hi]
    let k := (p i).natDegree
    have hh : Specialization.value u ((f i).coeff k) ≠ 0 := by
      rw [←coeff_map,←atTuple,h]
      exact leadingCoeff_ne_zero.mpr hi
    filter_upwards [(Specialization.continuous_value _).continuousAt.eventually_ne hh] with v hv
    apply le_natDegree_of_ne_zero
    rwa [atTuple,coeff_map]
  obtain ⟨v,hv,ha,hs⟩ := mem_closure_iff_nhds.mp (Specialization.algebraic_dense u) _ (eventually_all.mpr he)
  exact ⟨n,u,v,f,hs,ha,h,fun i => ((degree_le hs _).trans_eq (congrArg natDegree (h i))).antisymm (hv i)⟩

theorem coprime (h : Specialization.Specializes u v) {a b p q : Poly n}
    (he : atTuple u a * atTuple u p + atTuple u b * atTuple u q = 1) :
    IsCoprime (atTuple v p) (atTuple v q) := by
  refine ⟨atTuple v a,atTuple v b,?_⟩
  have hh : atTuple u (a*p+b*q) = atTuple u 1 := by simpa only [atTuple,Polynomial.map_add,
    Polynomial.map_mul,Polynomial.map_one] using he
  simpa only [atTuple,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one] using same h hh

theorem common (h : Specialization.Specializes u v) (p q : Poly n)
    (he : (atTuple u p).natDegree = (atTuple v p).natDegree) (hp : atTuple v p ≠ 0)
    (hh : ∃ t, (atTuple u p).eval t = 0 ∧ (atTuple u q).eval t = 0) :
    ∃ t, (atTuple v p).eval t = 0 ∧ (atTuple v q).eval t = 0 := by
  have hp' : atTuple u p ≠ 0 := by
    intro hn
    apply hp
    have ht : atTuple u p = atTuple u 0 := by rw [hn,atTuple,Polynomial.map_zero]
    simpa only [atTuple,Polynomial.map_zero] using same h ht
  have hr := (CycloSpecialization.common_root hp' (n:=q.natDegree) natDegree_map_le).mpr hh
  apply (CycloSpecialization.common_root hp (n:=q.natDegree) natDegree_map_le).mp
  rw [←he]
  unfold atTuple at hr ⊢
  rw [resultant_map_map] at hr ⊢
  exact h _ hr

theorem pencil (p q : Poly n) (x : algebraicClosure ℚ ℂ) :
    atTuple u (p - C (MvPolynomial.C x)*q) = atTuple u p - C (x:ℂ)*atTuple u q := by
  simp only [atTuple,Polynomial.map_sub,Polynomial.map_mul,map_C,Specialization.value,MvPolynomial.eval₂Hom_C]
  rfl

end
end ZilberPink.IncidenceCount.RatioDescent

/-!
# Complex coefficients and simultaneous algebraic values

After specializing an arbitrary complex rational parametrization
one obtains a parametrization over the algebraic numbers. Every
simultaneous algebraic pair value can be lifted, except possibly
the pair produced by a root at infinity of both new equations.
-/

namespace ZilberPink.IncidenceCount

open Set Coordinates Polynomial Specialization
noncomputable section

structure ComplexRatio where
  num : Polynomial ℂ
  den : Polynomial ℂ
  coprime : IsCoprime num den

def ComplexRatio.degree (f : ComplexRatio) := max f.num.natDegree f.den.natDegree

def ComplexRatio.value (f : ComplexRatio) (t x : ℂ) := f.den.eval t ≠ 0 ∧ x = f.num.eval t / f.den.eval t

namespace RatioDescent
variable {n : ℕ} {u v : Vec n} {f g : ComplexRatio}

private theorem value_iff {p q : Polynomial ℂ} (hc : IsCoprime p q) (t x : ℂ) :
    (q.eval t ≠ 0 ∧ x = p.eval t / q.eval t) ↔ (p - C x*q).eval t = 0 := by
  rw [eval_sub,eval_mul,eval_C,sub_eq_zero]
  refine ⟨fun h => ((eq_div_iff h.1).mp h.2).symm,fun h => ?_⟩
  have hn : q.eval t ≠ 0 := by
    intro ht
    obtain ⟨a,b,he⟩ := hc
    have hv := congrArg (Polynomial.eval t) he
    simp only [eval_add,eval_mul,eval_one,h,ht,mul_zero,add_zero] at hv
    exact zero_ne_one hv
  exact ⟨hn,(eq_div_iff hn).mpr h.symm⟩

structure Realization (u v : Vec n) (f : ComplexRatio) where
  p : Poly n
  q : Poly n
  orig_num : atTuple u p = f.num
  orig_den : atTuple u q = f.den
  alg : InvariantRatio
  alg_num : atTuple v p = alg.num
  alg_den : atTuple v q = alg.den
  deg : alg.degree = f.degree

theorem realizations {I : Type} [Fintype I] (f : I → ComplexRatio) :
    ∃ (n : ℕ) (u v : Vec n), Specialization.Specializes u v ∧ ∀ i, Nonempty (Realization u v (f i)) := by
  choose a b he using fun i => (f i).coprime
  let F := fun k : I × Fin 4 => ![(f k.1).num,(f k.1).den,a k.1,b k.1] k.2
  obtain ⟨n,u,v,P,hs,hv,hu,hd⟩ := family F
  refine ⟨n,u,v,hs,fun i => ?_⟩
  let p := P (i,0)
  let q := P (i,1)
  have hc : IsCoprime (atTuple v p) (atTuple v q) := by
    apply coprime hs (a:=P (i,2)) (b:=P (i,3))
    unfold p q
    rw [hu,hu,hu,hu]
    exact he i
  have ha (w : Poly n) (j) : IsAlgebraic ℚ ((atTuple v w).coeff j) := by
    rw [atTuple,coeff_map]
    exact algebraic_value hv _
  let g : InvariantRatio := ⟨atTuple v p,atTuple v q,ha p,ha q,hc⟩
  exact ⟨⟨p,q,hu (i,0),hu (i,1),g,rfl,rfl,congrArg₂ max (hd (i,0)) (hd (i,1))⟩⟩

/-- The only possible finite value contributed by infinity. -/
def limitValue (r : InvariantRatio) := r.num.coeff r.degree / r.den.coeff r.degree

private theorem coeff_ne (r : InvariantRatio) (h : 0 < r.degree) {x : ℂ} (hx : x ≠ limitValue r) :
    (r.num - C x * r.den).coeff r.degree ≠ 0 := by
  rw [coeff_sub,coeff_C_mul,sub_ne_zero]
  intro he
  by_cases h₀ : r.den.coeff r.degree = 0
  · have h₁ : r.num.coeff r.degree = 0 := by rw [he,h₀,mul_zero]
    have hl (p : Polynomial ℂ) (hd : r.degree = p.natDegree) (he : p.coeff r.degree = 0) : False := by
      rw [hd] at h he
      exact (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt h)) he
    rcases max_choice r.num.natDegree r.den.natDegree with hd|hd
    · exact hl _ hd h₁
    exact hl _ hd h₀
  exact hx ((eq_div_iff h₀).mpr he.symm)

def Realization.equation (R : Realization u v f) (x : algebraicClosure ℚ ℂ) :=
  R.p - C (MvPolynomial.C x) * R.q

theorem Realization.orig_eq (R : Realization u v f) (x : algebraicClosure ℚ ℂ) :
    atTuple u (R.equation x) = f.num - C (x:ℂ) * f.den := by
  rw [equation,pencil,R.orig_num,R.orig_den]

theorem Realization.alg_eq (R : Realization u v f) (x : algebraicClosure ℚ ℂ) :
    atTuple v (R.equation x) = R.alg.num - C (x:ℂ) * R.alg.den := by
  rw [equation,pencil,R.alg_num,R.alg_den]

theorem Realization.maintain (R : Realization u v f) (h : Specialization.Specializes u v)
    (x : algebraicClosure ℚ ℂ) (hf : 0 < f.degree) (hx : (x:ℂ) ≠ limitValue R.alg) :
    (atTuple u (R.equation x)).natDegree = (atTuple v (R.equation x)).natDegree ∧
      atTuple v (R.equation x) ≠ 0 := by
  have hl : (atTuple u (R.equation x)).natDegree ≤ f.degree := by
    rw [R.orig_eq]
    exact (natDegree_sub_le _ _).trans (max_le_max le_rfl (natDegree_C_mul_le _ _))
  have hh : f.degree ≤ (atTuple v (R.equation x)).natDegree := by
    rw [R.alg_eq,←R.deg]
    exact le_natDegree_of_ne_zero (coeff_ne R.alg (R.deg.symm ▸ hf) hx)
  exact ⟨(hl.trans hh).antisymm (degree_le h _),ne_zero_of_natDegree_gt (hf.trans_le hh)⟩

theorem Realization.transfer (R : Realization u v f) (S : Realization u v g)
    (h : Specialization.Specializes u v) (hf : 0 < f.degree) {t x y : ℂ}
    (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) (he : x ≠ limitValue R.alg)
    (hr : f.value t x) (hs : g.value t y) :
    ∃ a, R.alg.value a x ∧ S.alg.value a y := by
  let X : algebraicClosure ℚ ℂ := ⟨x,mem_algebraicClosure_iff.mpr hx⟩
  let Y : algebraicClosure ℚ ℂ := ⟨y,mem_algebraicClosure_iff.mpr hy⟩
  obtain ⟨hh,hp⟩ := R.maintain h X hf he
  have hk : ∃ t, (atTuple u (R.equation X)).eval t = 0 ∧ (atTuple u (S.equation Y)).eval t = 0 := by
    rw [R.orig_eq,S.orig_eq]
    exact ⟨t,(value_iff f.coprime t x).mp hr,(value_iff g.coprime t y).mp hs⟩
  obtain ⟨a,ha,hb⟩ := common h _ _ hh hp hk
  rw [R.alg_eq] at ha
  rw [S.alg_eq] at hb
  exact ⟨a,(value_iff R.alg.coprime a x).mpr ha,(value_iff S.alg.coprime a y).mpr hb⟩

end RatioDescent

open RatioDescent in
theorem ComplexRatio.gap_on {f g : ComplexRatio} (hf : 0 < f.degree) (hg : 0 < g.degree)
    (hd : f.degree ≠ g.degree) : HeightGap.On (fun x y => ∃ t, f.value t x ∧ g.value t y) := by
  obtain ⟨n,u,v,h,he⟩ := realizations ![f,g]
  let R : Realization u v f := Classical.choice (he 0)
  let S : Realization u v g := Classical.choice (he 1)
  obtain ⟨C,hC,hg'⟩ := InvariantRatio.gap (f:=R.alg) (g:=S.alg) (by rwa [R.deg,S.deg])
  refine ⟨C,hC,{(limitValue R.alg,limitValue S.alg)},finite_singleton _,fun x y hx hy ⟨t,ht,ht'⟩ hn => ?_⟩
  by_cases he : x = limitValue R.alg
  · have hne : y ≠ limitValue S.alg := fun h => hn (Prod.ext he h)
    obtain ⟨z,hz,hz'⟩ := S.transfer R h hg hy hx hne ht' ht
    exact hg' z x y hz' hz hx hy
  obtain ⟨z,hz,hz'⟩ := R.transfer S h hf hx hy he ht ht'
  exact hg' z x y hz hz' hx hy

end
end ZilberPink.IncidenceCount
