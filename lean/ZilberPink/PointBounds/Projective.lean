import ZilberPink.PointBounds.Conjugates
import ZilberPink.UpperChartsArithmeticPoints
import ZilberPink.Elliptic.Consequences
import ZilberPink.EllipticFieldBlocks
import ZilberPink.ParameterClosedFiber
import ZilberPink.AALArithmeticCurve
import ZilberPink.ComparisonPullbackCost
import ZilberPink.CurveBoundaryCover
import ZilberPink.ACLPoints
import ZilberPink.ProjectiveHeight
import ZilberPink.ComparisonAdjointFiniteness

/-!
# Coordinates, field degrees and Weil heights on a finite projection

To transport elliptic rank we only need to preserve a finite
set of complex coefficients. Degree and height estimates use
the arithmetic equations of the projection itself.
-/

namespace ZilberPink.ConjugateCount

/-!
## Cutting finite fibers by low-height equations
-/

noncomputable section

open Set Precision MvPolynomial Coordinates AffineLine
open scoped NumberField

private theorem height_units {K : Type} [Field K] [NumberField K] (v : K) (b : ℕ) :
    HeightLE v b ↔ LineApprox.absoluteHeight v ≤ (b:ℝ)*Real.log 2 := by
  rw [LineApprox.absoluteHeight,div_le_iff₀ (Nat.cast_pos.mpr Module.finrank_pos),HeightLE,mul_right_comm]

/-- Subtracting an algebraic value from a fixed polynomial increases
the degree of the coefficient field by at most the degree of the value. -/
theorem test_sub_root {n b h : ℕ} {f : MvPolynomial (Fin n) ℂ} (hf : f ∈ tests (Fin n) b)
    {p : Polynomial ℚ} (hp : Irreducible p) (hh : HeightAtMost p ((h:ℝ)*Real.log 2))
    {z : ℂ} (hz : Polynomial.aeval z p = 0) :
    f - C z ∈ tests (Fin n) (p.natDegree*b + b + h + 1) := by
  classical
  obtain ⟨K,hK,hF,σ,q,hd,hu,hv,hq⟩ := hf
  letI := hK
  letI := hF
  let E := σ.toRatAlgHom.fieldRange
  let e : K ≃ₐ[ℚ] E := AlgEquiv.ofInjective σ.toRatAlgHom σ.injective
  have : FiniteDimensional ℚ E := e.toLinearEquiv.finiteDimensional
  let L := IntermediateField.adjoin ℚ {z}
  have hi := (show IsAlgebraic ℚ z from ⟨p,hp.ne_zero,hz⟩).isIntegral
  have : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hi
  let J := L ⊔ E
  have : NumberField J := NumberField.of_module_finite ℚ J
  let φ := (IntermediateField.inclusion (show E ≤ J from le_sup_right)).toRingHom.comp
    e.toRingEquiv.toRingHom
  have hl : Module.finrank ℚ L ≤ p.natDegree := by
    rw [IntermediateField.adjoin.finrank hi]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ z hz) hp.ne_zero
  have hj := (IntermediateField.finrank_sup_le L E).trans
    (Nat.mul_le_mul hl (e.toLinearEquiv.finrank_eq.symm.le.trans hd))
  let z' : J := ⟨z,(show L ≤ J from le_sup_left) (IntermediateField.subset_adjoin ℚ _ (mem_singleton _))⟩
  have hz' : HeightLE z' h := by
    apply (height_units z' h).mpr
    apply hh.root hp
    rw [Polynomial.IsRoot,Polynomial.eval_map,← Polynomial.aeval_def]
    exact J.val.injective ((Polynomial.aeval_algHom_apply J.val z' p).symm.trans
      (hz.trans (map_zero _).symm))
  have he : (q.map φ).map (algebraMap J ℂ) = f := by
    rw [hq]
    ext i
    simp only [coeff_map]
    rfl
  refine ⟨J,inferInstance,inferInstance,algebraMap J ℂ,q.map φ - C z',
    hj.trans (by omega),?_,?_,by rw [map_sub,he,map_C];rfl⟩
  · have ht : (q.map φ).totalDegree ≤ b := by
      simpa only [totalDegree,support_map_of_injective _ φ.injective] using hu
    exact (totalDegree_sub _ _).trans (by rw [totalDegree_C];omega)
  intro i
  have ha : HeightLE ((q.map φ).coeff i) b := by
    rw [height_units,coeff_map,LineApprox.absoluteHeight_map]
    exact (height_units _ b).mp (hv i)
  have hc : HeightLE ((C z' : MvPolynomial (Fin n) J).coeff i) h := by
    rw [coeff_C]
    split <;> first | exact hz' | exact HeightLE.zero _
  change HeightLE _ _
  rw [coeff_sub,sub_eq_add_neg]
  exact (ha.add hc.neg).mono (by omega)

/-- A point of a finite fiber is an irreducible component of the
zero set of the parameter equation. -/
theorem chartCost_projection {B : ModelObj} {F : Finset ℂ} (G : B.M.CurveProjection F)
    (hG : G.Arithmetic) :
    ∃ b : ℕ, ∀ (p : Polynomial ℚ), Irreducible p → ∀ h : ℕ,
      HeightAtMost p ((h:ℝ)*Real.log 2) → ∀ x : B.X, Polynomial.aeval (coord (G.f x)) p = 0 →
        B.M.chartCost (ZilberPink.point x) ≤ p.natDegree*b + b + h + 1 := by
  classical
  obtain ⟨b,hb⟩ := (exists_test_iff G.param).mpr hG.parameter
  refine ⟨b,fun p hp h hh x hx => ?_⟩
  let q := G.param - C (coord (G.f x))
  apply Nat.sInf_le
  refine ⟨G.j,{q},⟨x,mem_singleton _,G.coord_ne x⟩,?_,?_,?_⟩
  · intro t ht
    rw [Finset.mem_singleton.mp ht]
    exact test_sub_root hb hp hh hx
  · intro y hy _ t ht
    rw [Finset.mem_singleton.mp ht,show y = x from hy]
    simp [q,G.parameter]
  intro Y hY hlt
  have hf : (Y : Set B.X).Finite := by
    apply ((G.finite ((model F).point (G.f x))).image B.M.value).subset
    intro y hy
    have hv := hY hy (G.coord_ne y) q (Finset.mem_singleton_self _)
    have he : G.f y = G.f x := coord_injective (by simpa [q,G.parameter,sub_eq_zero] using hv)
    exact ⟨B.M.point y,congrArg (model F).point he,rfl⟩
  have hd : IsClosed ((Y : Set B.X) \ {x}) := (hf.subset (fun _ hy => hy.1)).isClosed
  have hcov : (Y : Set B.X) ⊆ {x} ∪ ((Y : Set B.X) \ {x}) := by
    intro y hy
    by_cases he : y = x
    · exact .inl he
    exact .inr ⟨hy,he⟩
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp Y.isIrreducible.2
    _ _ isClosed_singleton hd hcov with he|he
  · exact hlt.not_ge he
  exact (he (hlt.le (mem_singleton x))).2 (mem_singleton x)

end

/-!
## Conjugacy on finite covers

The scalar graphs of the modular invariants are closed. It
suffices to fix the coefficients of finitely many equations
for the projection chart and those graphs.
-/

noncomputable section

open Set MvPolynomial Coordinates AffineLine Legendre.Factors

private theorem fixes_polynomials {n : ℕ} (T : Finset (MvPolynomial (Fin n) ℂ)) :
    ∃ S : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ S, σ a = a) →
      ∀ p ∈ T, ∀ x, eval (σ ∘ x) p = σ (eval x p) := by
  classical
  refine ⟨T.biUnion fun p => p.support.image p.coeff,fun σ hs p hp x => ?_⟩
  have he : p.map σ.toRingHom = p := by
    ext i
    rw [coeff_map]
    by_cases hi : i ∈ p.support
    · exact hs _ (Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩)
    rw [notMem_support_iff.mp hi,map_zero]
  have hm := MvPolynomial.map_eval σ.toRingHom x p
  rw [he] at hm
  exact hm.symm

private theorem fixes_zeros {n : ℕ} (E : Set (MvPolynomial (Fin n) ℂ)) :
    ∃ S : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ S, σ a = a) → ∀ x,
      (∀ p ∈ E, eval x p = 0) → ∀ p ∈ E, eval (σ ∘ x) p = 0 := by
  classical
  obtain ⟨T,hT,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset E).mp
    (IsNoetherian.noetherian (Ideal.span E))
  obtain ⟨S,hS⟩ := fixes_polynomials T
  refine ⟨S,fun σ hs x hx => ?_⟩
  have h : Submodule.span _ E ≤ RingHom.ker (eval (σ ∘ x)) := by
    rw [he]
    apply Submodule.span_le.mpr
    intro p hp
    change eval (σ ∘ x) p = 0
    rw [hS σ hs p hp,hx p (hT hp),map_zero]
  exact fun _ hp => h (Submodule.subset_span hp)

variable {B : ModelObj} {F : Finset ℂ} (G : B.M.CurveProjection F)

private theorem lift_chart :
    ∃ S : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ S, σ a = a) → ∀ x : B.X, ∀ y : Space F,
      σ (coord (G.f x)) = coord y → ∃ z : B.X, G.f z = y ∧ B.M.chart G.j z = σ ∘ B.M.chart G.j x := by
  classical
  obtain ⟨S,hS⟩ := fixes_zeros G.relations
  obtain ⟨R,hR⟩ := fixes_polynomials {G.param}
  refine ⟨S ∪ R,fun σ hs x y he => ?_⟩
  let u := B.M.chart G.j x
  have hu : eval (σ ∘ u) G.param = coord y := by
    rw [hR σ (fun a ha => hs a (Finset.mem_union_right S ha)) _ (Finset.mem_singleton_self _),
      show eval u G.param = _ from G.parameter x,he]
  have hv := hS σ (fun a ha => hs a (Finset.mem_union_left R ha)) u ((G.image u).mp (mem_range_self x)).1
  obtain ⟨z,hz⟩ := (G.image (σ ∘ u)).mpr ⟨hv,hu.symm ▸ coord_notMem y⟩
  exact ⟨z,coord_injective (by rw [←G.parameter z,hz,hu]),hz⟩

private theorem graph_constants {f : B.X → ℂ} (hf : IsClosed (B.M.scalarGraph f)) :
    ∃ S : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ S, σ a = a) → ∀ x z : B.X,
      B.M.chart G.j z = σ ∘ B.M.chart G.j x → f z = σ (f x) := by
  obtain ⟨E,hE⟩ := ProjectiveModel.scalarEquations_of_isClosed hf G.j
  let V := (finSuccEquiv ℂ B.n).symm '' E
  have he (x : B.X) (w : ℂ) : (∀ p ∈ V, eval (Fin.cons w (B.M.chart G.j x)) p = 0) ↔ w = f x := by
    rw [hE x (G.coord_ne x) w]
    have hv (q : Polynomial (MvPolynomial (Fin B.n) ℂ)) :
        eval (Fin.cons w (B.M.chart G.j x)) ((finSuccEquiv ℂ B.n).symm q) =
          q.eval₂ (eval₂Hom (RingHom.id ℂ) (B.M.chart G.j x)) w := by
      rw [eval_eq_eval_mv_eval',AlgEquiv.apply_symm_apply,Polynomial.eval_map]
      rfl
    constructor
    · exact fun hh q hq => (hv q).symm.trans (hh _ ⟨q,hq,rfl⟩)
    rintro hh _ ⟨q,hq,rfl⟩
    exact (hv q).trans (hh q hq)
  obtain ⟨S,hS⟩ := fixes_zeros V
  refine ⟨S,fun σ hs x z hz => ((he z _).mp ?_).symm⟩
  have ht : Fin.cons (σ (f x)) (B.M.chart G.j z) = σ ∘ Fin.cons (f x) (B.M.chart G.j x) := by
    rw [hz]
    funext i
    induction i using Fin.cases <;> rfl
  rw [ht]
  exact hS σ hs _ ((he x (f x)).mpr rfl)

theorem elliptic_projection_constants {k : ℕ} {W : Fin k → Variation B.M 2}
    (h : ∀ i, (W i).IsElliptic) :
    ∃ S : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ S, σ a = a) → ∀ x : B.X, ∀ y : Space F,
      σ (coord (G.f x)) = coord y → ∃ z : B.X, G.f z = y ∧
        (ellipticSum h).V.pointOrbitRank z = (ellipticSum h).V.pointOrbitRank x := by
  classical
  obtain ⟨U,hU⟩ := ellipticSum_presentation h B.smooth
  choose S hS using fun i => graph_constants G ((U i).isClosed_jValue_graph B.smooth)
  obtain ⟨R,hR⟩ := lift_chart G
  refine ⟨R ∪ Finset.univ.biUnion S,fun σ hs x y hxy => ?_⟩
  obtain ⟨z,hz,he⟩ := hR σ (fun a ha => hs a (Finset.mem_union_left _ ha)) x y hxy
  have hh (i) : (U i).jValue z = σ ((U i).jValue x) :=
    hS i σ (fun a ha => hs a (Finset.mem_union_right R
      (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩))) x z he
  refine ⟨z,hz,?_⟩
  rw [hU z,hU x,EllipticField.classes_conjugate σ (fun i => (U i).pos x x ((U i).covers x))
    (fun i => (U i).pos z z ((U i).covers z)) hh]

end

noncomputable section

open Set Precision Coordinates Separation AffineLine Legendre.Factors

/-- Algebraic coordinates of absolute logarithmic Weil height at
most H. The degree of their joint field is unrestricted. -/
def coordinateHeights {n : ℕ} (v : Vec n) (H : ℝ) : Prop :=
  ∀ i, IsAlgebraic ℚ (v i) ∧ HeightAtMost (minpoly ℚ (v i)) H

end

/-!
## The projective Weil height and the numerical locus
-/

noncomputable section

open Set Precision Coordinates Legendre.Factors
open scoped NumberField

/-- The given projective coordinates can be represented over a number
field with normalized logarithmic height at most H. The common
rescaling in the complex model need not be algebraic. -/
def ProjectiveHeightAtMost (B : ModelObj) (x : B.X) (H : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (v : Fin B.n → K) (a : ℂ),
    a ≠ 0 ∧ (∀ i, B.M.rep x i = a * σ (v i)) ∧ Height.logHeight v / Module.finrank ℚ K ≤ H

theorem ProjectiveHeightAtMost.coordinates {B : ModelObj} {x : B.X} {H : ℝ}
    (hx : ProjectiveHeightAtMost B x H) (j : Fin B.n) : coordinateHeights (B.M.chart j x) H := by
  obtain ⟨K,hK,hN,σ,v,a,ha,he,h⟩ := hx
  letI := hK
  letI := hN
  intro i
  rw [ProjectiveModel.chart,he i,he j,mul_div_mul_left _ _ ha,← map_div₀]
  let w := v i / v j
  have hw := IsAlgebraic.algHom σ.toRatAlgHom (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) w)
  refine ⟨hw,K,hK,hN,w,?_,?_⟩
  · rw [Polynomial.IsRoot,Polynomial.eval_map,← Polynomial.aeval_def]
    exact σ.injective ((Polynomial.aeval_algHom_apply σ.toRatAlgHom w _).symm.trans
      ((minpoly.aeval ℚ (σ w)).trans (map_zero _).symm))
  exact (div_le_div_of_nonneg_right (ProjectiveHeight.logHeight₁_div_le v i j)
    (Nat.cast_nonneg _)).trans h

end
end ZilberPink.ConjugateCount

/-!
## Degree of a point on an arithmetic finite cover

The field generated by all ratios of projective coordinates is
generated by the coordinates in any single valid chart. Monic
equations give a polynomial bound for the degree of that field
in terms of the degree of one parameter.
-/

namespace ZilberPink.ConjugateCount

open Set Precision Coordinates Separation AffineLine
open scoped NumberField
noncomputable section

variable {p : Polynomial ℚ}

theorem isRoot_of_eval {E : IntermediateField ℚ ℂ} (w : E)
    (hw : Polynomial.aeval (w:ℂ) p = 0) : (p.map (algebraMap ℚ E)).IsRoot w := by
  rw [Polynomial.IsRoot,Polynomial.eval_map,← Polynomial.aeval_def]
  exact E.val.injective ((Polynomial.aeval_algHom_apply E.val w _).symm.trans (hw.trans (map_zero _).symm))

theorem root_cost (hp : Irreducible p) {z : ℂ} (hz : Polynomial.aeval z p = 0)
    {h : ℕ} (hh : HeightAtMost p ((h:ℝ)*Real.log 2)) :
    Locus.ArithmeticCost (fun _ : Fin 1 => z) (Module.finrank ℚ Gaussian.field*p.natDegree) h := by
  let K := IntermediateField.adjoin ℚ {z}
  have hi := (show IsAlgebraic ℚ z from ⟨p,hp.ne_zero,hz⟩).isIntegral
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hi
  let J := Gaussian.field ⊔ K
  have : NumberField J := NumberField.of_module_finite ℚ J
  refine ⟨J,inferInstance,le_sup_left,fun _ => (show K ≤ J from le_sup_right)
    (IntermediateField.subset_adjoin ℚ _ (mem_singleton _)),?_,?_⟩
  · apply (IntermediateField.finrank_sup_le _ _).trans
    rw [IntermediateField.adjoin.finrank hi]
    exact Nat.mul_le_mul_left _ (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ z hz) hp.ne_zero)
  intro E hE _ u hu i
  letI := hE
  apply (height_units _ _).mpr
  exact hh.root hp (isRoot_of_eval (u i) (by rw [show (u i : ℂ) = z from congrFun hu i];exact hz))

def coordinateDegree {n : ℕ} (v : Vec n) : ℕ :=
  Module.finrank ℚ (IntermediateField.adjoin ℚ (range v))

/-- Use the absolute degree of the point itself. Taking a larger
field of definition in the height condition does not affect it. -/
def projectiveDegree (B : ModelObj) (x : B.X) : ℕ :=
  Module.finrank ℚ (IntermediateField.adjoin ℚ (⋃ j, range (B.M.chart j x)))

theorem projectiveDegree_eq_chart {B : ModelObj} (x : B.X) {j : Fin B.n} (hj : B.M.rep x j ≠ 0) :
    projectiveDegree B x = coordinateDegree (B.M.chart j x) := by
  let K := IntermediateField.adjoin ℚ (range (B.M.chart j x))
  have hi (i) : B.M.chart j x i ∈ K := IntermediateField.subset_adjoin ℚ _ (mem_range_self i)
  have he : IntermediateField.adjoin ℚ (⋃ i, range (B.M.chart i x)) = K := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      intro z hz
      obtain ⟨i,k,rfl⟩ := mem_iUnion.mp hz
      have hh : B.M.chart i x k = B.M.chart j x k / B.M.chart j x i := by
        unfold ProjectiveModel.chart
        by_cases h : B.M.rep x i = 0
        · simp [h]
        field_simp
      rw [hh]
      exact K.div_mem (hi k) (hi i)
    exact IntermediateField.adjoin.mono ℚ _ _ (subset_iUnion (fun i => range (B.M.chart i x)) j)
  unfold projectiveDegree
  rw [he]
  rfl

private theorem degree_of_cost {n d h : ℕ} {v : Vec n} (hv : Locus.ArithmeticCost v d h) :
    coordinateDegree v ≤ d := by
  obtain ⟨J,hJ,_,hj,hd,_⟩ := hv
  letI := hJ
  have hj' : IntermediateField.adjoin ℚ (range v) ≤ J := IntermediateField.adjoin_le_iff.mpr (range_subset_iff.mpr hj)
  exact (IntermediateField.finrank_le_of_le_right hj').trans hd

private theorem scalar_height {d h : ℕ} {z : ℂ} (hz : Locus.ArithmeticCost (fun _ : Fin 1 => z) d h) :
    HeightAtMost (minpoly ℚ z) ((h:ℝ)*Real.log 2) := by
  obtain ⟨J,hJ,_,hj,_,hh⟩ := hz
  letI := hJ
  let w : J := ⟨z,hj 0⟩
  exact ⟨J,inferInstance,hJ,w,isRoot_of_eval w (minpoly.aeval ℚ z),
    (height_units w h).mp (hh J le_rfl (fun _ => w) rfl 0)⟩

private theorem cost_for_chart {n : ℕ} (hn : 0 < n) {v : Vec n} {h : ℕ}
    (hh : coordinateHeights v ((h:ℝ)*Real.log 2)) : ∃ d, Locus.ArithmeticCost v d h := by
  have ht (i) := root_cost (minpoly.irreducible (hh i).1.isIntegral) (minpoly.aeval ℚ (v i)) (hh i).2
  obtain ⟨d,hd⟩ := Finite.exists_le fun i => Module.finrank ℚ Gaussian.field*(minpoly ℚ (v i)).natDegree
  exact ⟨d^n,Locus.ArithmeticCost.of_coordinates hn (fun i => (ht i).mono (hd i) le_rfl)⟩

open MvPolynomial in
private theorem bivariate_equation (P : Polynomial (Polynomial ℂ)) :
    ∃ p : MvPolynomial (Fin 2) ℂ, ∀ z : Vec 2, eval z p = P.eval₂ (Polynomial.evalRingHom (z 1)) (z 0) := by
  let e := fun R : Polynomial ℂ => ∑ j ∈ Finset.range (R.natDegree+1), C (R.coeff j)*X (1 : Fin 2)^j
  have he (R : Polynomial ℂ) (z : Vec 2) : eval z (e R) = R.eval (z 1) := by
    simp only [e,map_sum,map_mul,map_pow,eval_C,eval_X,Polynomial.eval_eq_sum_range]
  refine ⟨∑ i ∈ Finset.range (P.natDegree+1), e (P.coeff i) * X 0 ^ i,fun z => ?_⟩
  simp only [map_sum,map_mul,map_pow,eval_X,he,Polynomial.eval₂_eq_sum_range]
  rfl

private theorem monic_cost (q : Polynomial (Polynomial ℂ)) (hq : q.Monic) :
    ∃ C : ℕ, ∀ (t w : ℂ), IsAlgebraic ℚ w → q.eval₂ (Polynomial.evalRingHom t) w = 0 →
      ∀ {d h : ℕ}, Locus.ArithmeticCost (fun _ : Fin 1 => t) d h →
        Locus.ArithmeticCost (fun _ : Fin 1 => w) (C*d) (C*(1+h)) := by
  obtain ⟨p,hp⟩ := bivariate_equation q
  obtain ⟨C,hC⟩ := algebraic_fiber_cost (n:=1) {p}
  refine ⟨C,fun t w hw he d h ht => ?_⟩
  have hb (z : ℂ) : MvPolynomial.eval (Fin.cons z (fun _ : Fin 1 => t)) p =
      q.eval₂ (Polynomial.evalRingHom t) z := hp _
  apply hC ht hw
  · rintro _ rfl
    exact (hb w).trans he
  have hf := Polynomial.finite_setOf_isRoot (hq.map (Polynomial.evalRingHom t)).ne_zero
  obtain ⟨a,ha⟩ := (hf.preimage (Nat.cast_injective (R:=ℂ)).injOn).exists_notMem
  refine ⟨(a:ℂ),?_,p,mem_singleton _,?_⟩
  · simpa using (isAlgebraic_algebraMap (A:=ℂ) (a:ℚ))
  rw [hb,Polynomial.eval₂_eq_eval_map]
  exact ha

variable {B : ModelObj} {F : Finset ℂ} (G : B.M.CurveProjection F)

/-- The constants depend on the projection and not on the point or
its height bound. The parameter height grows at most linearly in
the uniform bound on the normalized coordinate heights. -/
theorem projection_height_degree (hG : G.Arithmetic) :
    ∃ C D : ℕ, ∀ x h, coordinateHeights (B.M.chart G.j x) ((h:ℕ)*Real.log 2) →
      let z := coord (G.f x)
      IsAlgebraic ℚ z ∧ HeightAtMost (minpoly ℚ z) ((C*(1+h):ℕ)*Real.log 2) ∧
        coordinateDegree (B.M.chart G.j x) ≤ (D*(minpoly ℚ z).natDegree)^B.n := by
  classical
  have hn : 0 < B.n := Nat.zero_le _ |>.trans_lt G.j.isLt
  obtain ⟨C,hC⟩ := arithmetic_ratio_cost G.param 1
  choose q hq hq' using G.monic
  choose b hb using fun i => monic_cost (q i) (hq i)
  obtain ⟨D,hD⟩ := Finite.exists_le b
  refine ⟨C,D*Module.finrank ℚ Gaussian.field,fun x h hx => ?_⟩
  let z := coord (G.f x)
  obtain ⟨d,hd⟩ := cost_for_chart hn hx
  have ha := (hG.algebraicPoint_iff x).mp (B.M.algebraicPoint_of_chart (G.coord_ne x) (fun i => (hx i).1))
  have hh := scalar_height (hC hd (by simp) ha (by simp [G.parameter]))
  have he := root_cost (minpoly.irreducible ha.isIntegral) (minpoly.aeval ℚ z) hh
  have hg (i : Fin B.n) := (hb i z _ (hx i).1 (hq' i x) he).mono
    (Nat.mul_le_mul_right _ (hD i)) (Nat.mul_le_mul_right _ (hD i))
  refine ⟨ha,hh,?_⟩
  rw [mul_assoc]
  exact degree_of_cost (Locus.ArithmeticCost.of_coordinates hn hg)

end
end ZilberPink.ConjugateCount
namespace ZilberPink.ConjugateCount

open Set Coordinates Legendre.Factors
noncomputable section

variable {B : ModelObj}

/-- The degree is positive for points described by a number
field. It depends only on the projective point. -/
theorem ProjectiveHeightAtMost.degree_pos {x : B.X} {H : ℝ} (hx : ProjectiveHeightAtMost B x H) :
    0 < projectiveDegree B x := by
  obtain ⟨j,hj⟩ := Segre.exists_nonzero (B.M.nonzero x)
  rw [projectiveDegree_eq_chart x hj,coordinateDegree]
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (range (B.M.chart j x))) :=
    IntermediateField.finiteDimensional_adjoin (by
      rintro _ ⟨i,rfl⟩
      exact (hx.coordinates j i).1.isIntegral)
  exact Module.finrank_pos

theorem projectiveDegree_le {x : B.X} {K : Type} [Field K] [NumberField K]
    (σ : K →+* ℂ) (v : Fin B.n → K) {a : ℂ} (ha : a ≠ 0)
    (hv : ∀ i, B.M.rep x i = a*σ (v i)) : projectiveDegree B x ≤ Module.finrank ℚ K := by
  obtain ⟨j,hj⟩ := Segre.exists_nonzero (B.M.nonzero x)
  rw [projectiveDegree_eq_chart x hj,coordinateDegree]
  let E := σ.toRatAlgHom.fieldRange
  let e : K ≃ₐ[ℚ] E := AlgEquiv.ofInjective σ.toRatAlgHom σ.injective
  have : FiniteDimensional ℚ E := e.toLinearEquiv.finiteDimensional
  have ht : IntermediateField.adjoin ℚ (range (B.M.chart j x)) ≤ E := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    rw [ProjectiveModel.chart,hv i,hv j,mul_div_mul_left _ _ ha,← map_div₀]
    exact (e (v i / v j)).property
  exact (IntermediateField.finrank_le_of_le_right ht).trans e.toLinearEquiv.finrank_eq.symm.le

end
end ZilberPink.ConjugateCount
