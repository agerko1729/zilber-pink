import ZilberPink.PointBounds.Elliptic
import ZilberPink.TriangleCuspEquations
import ZilberPink.PeriodRationalCofinite

/-!
# Comparing two scalar functions on an algebraic curve

A polynomial relation between the two functions bounds the height
and degree in either direction. A nonconstant function has finite
fibers, so only finitely many points need be discarded when the
relation has identically zero specializations.
-/

namespace ZilberPink.ConjugateCount

open Set Coordinates AffineLine Legendre.TriangleCusp Precision MvPolynomial
noncomputable section
variable {B : ModelObj} {P Q : Finset ℂ}

private theorem ratio {g : B.X → Space Q} (h : B.M.RegularInCharts (model Q) g)
    {x : B.X} {i : Fin B.n} (hi : B.M.rep x i ≠ 0) :
    ∃ (U : Set B.X) (A D : PrimeChart.Pol B.n), IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U,
      eval (B.M.chart i y) D ≠ 0 ∧ coord (g y) = eval (B.M.chart i y) A / eval (B.M.chart i y) D := by
  obtain ⟨U,j,F,D,ho,hx,he⟩ := h.source_chart hi
  refine ⟨U,F 1 * D 0,D 1 * F 0,ho,hx,fun y hy => ?_⟩
  obtain ⟨_,hh,hr⟩ := he y hy
  obtain ⟨hP,hp⟩ := hr 0
  obtain ⟨hD,hd⟩ := hr 1
  have hn : (model Q).chart j (g y) 0 ≠ 0 := div_ne_zero one_ne_zero hh
  have hn' : eval (B.M.chart i y) (F 0) ≠ 0 := fun he => hn (by rw [hp,he,zero_div])
  have ht : (model Q).chart j (g y) 1 / (model Q).chart j (g y) 0 = coord (g y) := by
    change (coord _ / _) / (1 / _) = _
    rw [div_div_div_cancel_right₀ hh,div_one]
  rw [map_mul,map_mul,←ht,hp,hd]
  exact ⟨mul_ne_zero hD hn',by field_simp⟩

variable {f : B.X → Space P} {g : B.X → Space Q}

private theorem line_relation (hf : B.M.RegularInCharts (model P) f) (hg : B.M.RegularInCharts (model Q) g)
    (hd : sdim (whole B.X) ≤ 1) :
    ∃ p : PrimeChart.Pol 2, p ≠ 0 ∧ ∀ x, eval ![coord (f x),coord (g x)] p = 0 := by
  let u := fun x => ![coord (f x),coord (g x)]
  have h : B.M.RegularInCharts (target 2).M (into ∘ u) := by
    intro x
    obtain ⟨i,hi⟩ := Segre.exists_nonzero (B.M.nonzero x)
    have hv (j : Fin 2) : ∃ (U : Set B.X) (A D : PrimeChart.Pol B.n), IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U,
        eval (B.M.chart i y) D ≠ 0 ∧ u y j = eval (B.M.chart i y) A / eval (B.M.chart i y) D := by
      fin_cases j
      · exact ratio hf hi
      exact ratio hg hi
    choose U A D ho hu he using hv
    let V := {y | B.M.rep y i ≠ 0} ∩ ⋂ j, U j
    refine ⟨V,i,(0:Fin 3),Fin.cons 1 A,Fin.cons 1 D,(B.M.isOpen_chartDomain i).inter (isOpen_iInter_of_finite ho),
      ⟨hi,mem_iInter.mpr hu⟩,fun y hy => ?_⟩
    refine ⟨hy.1,AffinePrincipal.nonzero _ _,?_⟩
    have ht : (target 2).M.chart (0:Fin 3) ((into ∘ u) y) = Fin.cons 1 (u y) := AffinePrincipal.chart_into _ _
    rw [ht]
    intro j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp
    simp only [Fin.cons_succ]
    exact he l y (mem_iInter.mp hy.2 l)
  let Z := h.imageClosure (whole B.X)
  have hn : (Z : Set (target 2).X) ≠ univ := by
    intro he
    have heq : Z = whole (target 2).X := SetLike.coe_injective he
    have hs : sdim Z ≤ 1 := (h.sdim_imageClosure_le _).trans hd
    rw [heq,show sdim (whole (target 2).X) = 2 from AffinePrincipal.dimension _ _] at hs
    omega
  obtain ⟨p,hp,he⟩ := AffinePrincipal.exists_separator _ _ Z.isClosed hn
  refine ⟨p,hp,fun x => ?_⟩
  have ht := he (into (u x)) (subset_closure ⟨x,mem_univ _,rfl⟩)
  simpa only [into,AffinePrincipal.back_into] using ht

private theorem finite_degenerate {p : PrimeChart.Pol 2} (hp : p ≠ 0) :
    {v : ℂ | ∀ a : ℂ, IsAlgebraic ℚ a → eval ![a,v] p = 0}.Finite := by
  let T := {v : ℂ | ∀ a : ℂ, IsAlgebraic ℚ a → eval ![a,v] p = 0}
  by_contra ht
  apply hp
  let S := range (fun a : ℕ => (a:ℂ))
  apply MvPolynomial.funext_set ![S,T]
  · intro i
    fin_cases i
    · exact infinite_range_of_injective Nat.cast_injective
    exact ht
  intro x hx
  obtain ⟨a,ha⟩ := hx 0 (mem_univ _)
  have hz : x 1 ∈ T := hx 1 (mem_univ _)
  have he : x = ![(a:ℂ),x 1] := by ext i;fin_cases i;exact ha.symm;rfl
  rw [map_zero,he]
  exact hz _ (by simpa using (isAlgebraic_algebraMap (A:=ℂ) (a:ℚ)))

theorem scalar_finite_fiber (hf : B.M.RegularInCharts (model P) f)
    (hd : sdim (whole B.X) ≤ 1) (hn : ¬∃ v, ∀ x, coord (f x) = v) (v : ℂ) :
    {x | coord (f x) = v}.Finite := by
  by_cases he : ∃ x, coord (f x) = v
  · obtain ⟨x,rfl⟩ := he
    have hg : {y | coord (f y) = coord (f x)} = f ⁻¹' {f x} :=
      ext fun y => ⟨fun h => coord_injective h,fun h => congrArg coord h⟩
    apply B.M.finite_proper_curve hd _ (subset_univ _) (fun h => hn ⟨_,fun x => h (mem_univ _)⟩)
    rw [hg]
    letI := (model P).t1
    exact isClosed_singleton.preimage hf.continuous
  exact finite_empty.subset (fun x hx => (he ⟨x,hx⟩).elim)

theorem curve_scalar_cost (hf : B.M.RegularInCharts (model P) f) (hg : B.M.RegularInCharts (model Q) g)
    (hd : sdim (whole B.X) ≤ 1) (hn : ∀ v, {x | coord (g x) = v}.Finite) :
    ∃ (C : ℕ) (E : Set B.X), E.Finite ∧ ∀ x ∉ E, IsAlgebraic ℚ (coord (f x)) → ∀ d u : ℕ,
      Locus.ArithmeticCost (fun _ : Fin 1 => coord (g x)) d u →
      Locus.ArithmeticCost (fun _ : Fin 1 => coord (f x)) (C*d) (C*(1+u)) := by
  obtain ⟨p,hp,he⟩ := line_relation hf hg hd
  obtain ⟨C,hC⟩ := algebraic_fiber_cost (n:=1) {p}
  let T := {v : ℂ | ∀ a : ℂ, IsAlgebraic ℚ a → eval ![a,v] p = 0}
  let E := ⋃ v ∈ T, {x | coord (g x) = v}
  refine ⟨C,E,(finite_degenerate hp).biUnion (fun v _ => hn v),fun x hx hz d u hu => ?_⟩
  have hh : ¬∀ a : ℂ, IsAlgebraic ℚ a → eval ![a,coord (g x)] p = 0 :=
    fun h => hx (Set.mem_iUnion₂.mpr ⟨_,h,rfl⟩)
  push Not at hh
  obtain ⟨a,ha,hn⟩ := hh
  have hv (v : ℂ) : Fin.cons v (fun _ : Fin 1 => coord (g x)) = ![v,coord (g x)] := by
    ext i;fin_cases i <;> rfl
  apply hC hu hz
  · rintro _ rfl
    rw [hv]
    exact he x
  exact ⟨a,ha,p,mem_singleton _,by rwa [hv]⟩

end
end ZilberPink.ConjugateCount

/-!
# Counting with the Weil height of a nonconstant scalar

This includes the case where the scalar comes from one moving
factor of an elliptic sum. No control of the height in the other
factors is needed.
-/

namespace ZilberPink.ConjugateCount

open Set Coordinates Precision Legendre.Factors AffineLine Separation
open scoped NumberField
noncomputable section

private theorem degree_height {d h : ℕ} {z : ℂ} (hz : Locus.ArithmeticCost (fun _ : Fin 1 => z) d h) :
    (minpoly ℚ z).natDegree ≤ d ∧ HeightAtMost (minpoly ℚ z) ((h:ℝ)*Real.log 2) := by
  have hi : IsIntegral ℚ z := (hz.algebraic 0).isIntegral
  obtain ⟨J,hJ,_,hj,hd,hh⟩ := hz
  letI := hJ
  let w : J := ⟨z,hj 0⟩
  constructor
  · rw [←IntermediateField.adjoin.finrank hi]
    exact (IntermediateField.finrank_le_of_le_right (IntermediateField.adjoin_simple_le_iff.mpr w.property)).trans hd
  refine ⟨J,inferInstance,hJ,w,?_,?_⟩
  · rw [Polynomial.IsRoot,Polynomial.eval_map,←Polynomial.aeval_def]
    exact J.val.injective ((Polynomial.aeval_algHom_apply J.val w _).symm.trans
      ((minpoly.aeval ℚ z).trans (map_zero _).symm))
  rw [LineApprox.absoluteHeight,div_le_iff₀ (Nat.cast_pos.mpr Module.finrank_pos),mul_right_comm]
  exact hh J le_rfl (fun _ => w) rfl 0

/-- A degree measured at the value itself, with arbitrary fixed
height multiplier and exponent. -/
def polyHeight (H : ℝ) (k : ℕ) (z : ℂ) :=
  IsAlgebraic ℚ z ∧ HeightAtMost (minpoly ℚ z) (H*((minpoly ℚ z).natDegree:ℝ)^k)

variable {B : ModelObj} {P Q : Finset ℂ} {g : B.X → Space Q}

private theorem scalar_projection (G : B.M.CurveProjection P) (hG : G.Arithmetic)
    (hg : B.M.RegularInCharts (model Q) g)
    (hn : ∀ v, {x | coord (g x) = v}.Finite)
    (hσ : ∀ σ x, coord (g (hG.stable.act σ x)) = σ (coord (g x))) (H : ℝ) (k : ℕ) :
    ∃ (M : ℕ) (E : Set B.X), E.Finite ∧ ∀ x ∉ E, polyHeight H k (coord (g x)) →
      let z := coord (G.f x)
      IsAlgebraic ℚ z ∧ HeightAtMost (minpoly ℚ z) ((M*(minpoly ℚ z).natDegree^k:ℕ)*Real.log 2) := by
  have hd : sdim (whole B.X) ≤ 1 := by simp only [sdim,←G.smooth.eq_height,Nat.cast_one,le_refl]
  obtain ⟨C,E,hE,hC⟩ := curve_scalar_cost G.regular hg hd hn
  obtain ⟨D,F,hF,hD⟩ := curve_scalar_cost hg G.regular hd G.finite_fiber
  obtain ⟨b,hb⟩ := exists_nat_ge (H/Real.log 2)
  have hh : H ≤ (b:ℝ)*Real.log 2 := (div_le_iff₀ (Real.log_pos (by norm_num))).mp hb
  let d := Module.finrank ℚ Gaussian.field
  let M := C*(1+b*(D*d)^k)
  refine ⟨M,E ∪ F,hE.union hF,fun x hx ht => ?_⟩
  let z := coord (G.f x)
  let v := coord (g x)
  have ha : IsAlgebraic ℚ z := by
    apply (hG.algebraicPoint_iff x).mp
    apply hG.stable.algebraicPoint_of_finite_orbit
    apply (hn v).subset
    rintro _ ⟨σ,rfl⟩
    exact (hσ σ x).trans (σ.fix ht.1)
  let p := (minpoly ℚ v).natDegree
  let q := (minpoly ℚ z).natDegree
  have h₁ : H*(p:ℝ)^k ≤ (b*p^k:ℕ)*Real.log 2 := by
    rw [Nat.cast_mul,Nat.cast_pow,mul_right_comm]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  have hv := root_cost (minpoly.irreducible ht.1.isIntegral) (minpoly.aeval ℚ v) (ht.2.mono h₁)
  have hz := (degree_height (hC x (fun h => hx (.inl h)) ha _ _ hv)).2
  have hq := root_cost (minpoly.irreducible ha.isIntegral) (minpoly.aeval ℚ z) hz
  have hp : p ≤ D*d*q := by
    rw [mul_assoc]
    exact (degree_height (hD x (fun h => hx (.inr h)) ht.1 _ _ hq)).1
  have h₂ : C*(1+b*p^k) ≤ M*q^k := calc
    _ ≤ C*(q^k+b*(D*d*q)^k) := Nat.mul_le_mul_left C (Nat.add_le_add
      (one_le_pow₀ (minpoly.natDegree_pos ha.isIntegral)) (Nat.mul_le_mul_left b (Nat.pow_le_pow_left hp _)))
    _ = _ := by unfold M;rw [mul_pow];ring
  exact ⟨ha,hz.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₂) (Real.log_nonneg (by norm_num)))⟩

theorem finite_scalar_height (hB : B.M.StableOverAlgebraics) (hd : sdim (whole B.X) ≤ 1)
    {n : ℕ} {W : Fin n → Variation B.M 2} (h : ∀ i, (W i).IsElliptic)
    (hg : B.M.RegularInCharts (model Q) g) (hn : ∀ v, {x | coord (g x) = v}.Finite)
    (hσ : ∀ σ x, coord (g (hB.act σ x)) = σ (coord (g x))) (H : ℝ) (k : ℕ) :
    {x : B.X | x ∈ (ellipticSum h).V.exceptionalPoints ∧ polyHeight H k (coord (g x))}.Finite := by
  rcases subsingleton_or_nontrivial B.X with hX|hX
  · letI := hX
    exact Set.toFinite _
  letI := hX
  obtain ⟨A,hA,hi,hl,_⟩ := hB.exists_embedded_surjective_curve B.smooth
  have hc := ProjectiveModel.SurjectiveCurve.cofinite_of_embedding B.M A hd hi.injective hl
  obtain ⟨M,E,hE,hM⟩ := scalar_projection A.proj hA.proj (hg.comp A.regular)
    (fun v => (hn v).preimage hi.injective.injOn)
    (fun σ x => by simp only [Function.comp_apply,hA.commutes,hσ]) H k
  let V := (ellipticSum h).V
  let U := fun i => (W i).pullback A.regular
  have hU : ∀ i, (U i).IsElliptic := h
  have he : ellipticSum hU = WeightedVariation.pullback A.regular (ellipticSum h) := by
    unfold ellipticSum joint
    rw [WeightedVariation.pullback_sum,List.map_ofFn]
    rfl
  have hf := finite_elliptic_poly_projection A.proj hA.proj hU M k
  rw [he] at hf
  have hv := V.exceptionalPoints_surjectiveCurve B.smooth A ((V.period_le_sdim _).trans hd)
  apply (((hE.union hf).image A.f).union hc).subset
  rintro x ⟨hx,hh⟩
  by_cases hy : x ∈ range A.f
  · obtain ⟨y,rfl⟩ := hy
    refine .inl ⟨y,?_,rfl⟩
    by_cases hz : y ∈ E
    · exact .inl hz
    have hw : y ∈ (V.pullback A.regular).exceptionalPoints := by rwa [hv]
    exact .inr ⟨hw,hM y hz hh⟩
  exact .inr hy

end
end ZilberPink.ConjugateCount
