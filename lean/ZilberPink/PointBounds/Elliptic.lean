import ZilberPink.PointBounds.Projective

/-!
# Polynomial height and numerical exceptions for elliptic sums

The fiber cost and point rank estimates give many conjugates
with controlled certificates. Use the global analytic count.
An upper bound for the height of all exceptions remains open.
-/

namespace ZilberPink.ConjugateCount

open Set Coordinates AffineLine Legendre.Factors
noncomputable section

variable {B : ModelObj} {F : Finset ℂ} (G : B.M.CurveProjection F)

private theorem growth_bound (A K b M k d : ℕ) (hd : 1 ≤ d) :
    A*(2+(d*b+b+M*d^k+1))^K ≤ (A*(2*b+M+3)^K)*d^((k+1)*K) := by
  have h₁ : 1 ≤ d^k := one_le_pow₀ hd
  have h₂ : d ≤ d^(k+1) := by rw [pow_succ];exact le_mul_of_one_le_left' h₁
  have h₃ : d^k ≤ d^(k+1) := pow_le_pow_right₀ hd (by omega)
  have h₄ : 2+(d*b+b+M*d^k+1) ≤ (2*b+M+3)*d^(k+1) := by
    nlinarith only [Nat.mul_le_mul_right b h₂,Nat.mul_le_mul_left M h₃,
      Nat.mul_le_mul_left (b+3) (hd.trans h₂)]
  calc
    _ ≤ A*((2*b+M+3)*d^(k+1))^K := Nat.mul_le_mul_left A (Nat.pow_le_pow_left h₄ _)
    _ = _ := by rw [mul_pow,←mul_assoc,pow_mul]

/-- Arithmetic reduction for an arbitrary integral variation.
Only the loss condition has to transport, possibly to a
different lift of the conjugate parameter. -/
theorem finite_poly_projection_of_comparison {r : ℕ} (V : Variation B.M r)
    (hG : G.Arithmetic)
    (S : Finset ℂ) (hs : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ S, σ a = a) → ∀ x : B.X, ∀ y : Space F,
      V.highOrbitLoss x → σ (coord (G.f x)) = coord y → ∃ z, G.f z = y ∧ V.highOrbitLoss z)
    (A K : ℕ) (hcost : ∀ z, V.highOrbitLoss z → IsAlgebraic ℚ (coord (G.f z)) →
      V.lossCost z ≤ A*(2+B.M.chartCost (ZilberPink.point z))^K) (M k : ℕ) :
    {x : B.X | V.highOrbitLoss x ∧ IsAlgebraic ℚ (coord (G.f x)) ∧
      let p := minpoly ℚ (coord (G.f x))
      HeightAtMost p ((M*p.natDegree^k:ℕ)*Real.log 2)}.Finite := by
  classical
  obtain ⟨δ,hδ,hp⟩ := fixed_packet F S
  obtain ⟨b,hb⟩ := chartCost_projection G hG
  let a := A*(2*b+M+3)^K
  let e := (k+1)*K
  have hd : sdim (whole B.X) ≤ 1 := by simp only [sdim,← G.smooth.eq_height,Nat.cast_one,le_refl]
  have hf := finite_packets_global V hd (coord ∘ G.f) a δ e hδ
  apply (hf.biUnion (fun u _ => G.finite_fiber u)).subset
  rintro x ⟨hx,ha,hh⟩
  let p := minpoly ℚ (coord (G.f x))
  have hi : Irreducible p := minpoly.irreducible ha.isIntegral
  have hy : coord (G.f x) ∈ conjugates p := (mem_conjugates_iff hi).mpr (minpoly.aeval ..)
  obtain ⟨E,hE,he⟩ := hp p hi (G.f x) hy
  have hL (y : E) : ∃ z, G.f z = y.val ∧ V.highOrbitLoss z ∧ V.lossCost z ≤ a*p.natDegree^e := by
    obtain ⟨hy',σ,hσ,hxy⟩ := he y.val y.property
    obtain ⟨z,hz,hl⟩ := hs σ hσ x y.val hx hxy
    have hroot : Polynomial.aeval (coord (G.f z)) p = 0 := by
      rw [hz]; exact (mem_conjugates_iff hi).mp hy'
    have h₁ := growth_bound A K b M k p.natDegree (minpoly.natDegree_pos ha.isIntegral)
    have ht := hb p hi (M*p.natDegree^k) hh z hroot
    exact ⟨z,hz,hl,(hcost z hl ⟨p,hi.ne_zero,hroot⟩).trans
      ((Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_left ht 2) K)).trans h₁)⟩
  choose z hz hl ht using hL
  have hzi : Function.Injective z := fun i j h => Subtype.ext
    ((hz i).symm.trans ((congrArg G.f h).trans (hz j)))
  refine Set.mem_iUnion₂.mpr ⟨coord (G.f x),⟨p,hi,hy,E.attach.image z,?_,?_⟩,rfl⟩
  · simpa only [Finset.card_image_of_injective _ hzi,Finset.card_attach] using hE
  intro v hv
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
  refine ⟨?_,hl j,by exact_mod_cast ht j⟩
  rw [Function.comp_apply,hz]
  exact (he j.val j.property).1

theorem finite_elliptic_poly_projection (hG : G.Arithmetic) {k : ℕ} {W : Fin k → Variation B.M 2}
    (h : ∀ i, (W i).IsElliptic) (M e : ℕ) :
    {x : B.X | x ∈ (ellipticSum h).V.exceptionalPoints ∧ IsAlgebraic ℚ (coord (G.f x)) ∧
      let p := minpoly ℚ (coord (G.f x))
      HeightAtMost p ((M*p.natDegree^e:ℕ)*Real.log 2)}.Finite := by
  let V := (ellipticSum h).V
  let r := (ellipticSum h).r
  obtain ⟨S,hs⟩ := elliptic_projection_constants G h
  have hl : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ S, σ a = a) → ∀ x : B.X, ∀ y : Space F,
      V.highOrbitLoss x → σ (coord (G.f x)) = coord y → ∃ z, G.f z = y ∧ V.highOrbitLoss z := by
    intro σ hσ x y hx hxy
    obtain ⟨z,hz,hv⟩ := hs σ hσ x y hxy
    refine ⟨z,hz,?_⟩
    simp only [Variation.highOrbitLoss,Variation.domain_point] at hx ⊢
    exact hv.symm ▸ hx
  obtain ⟨Q,N,t,ht⟩ := Legendre.IsogenyHeight.ellipticSum_bases h B.smooth hG.stable
  obtain ⟨A,hA⟩ := RationalAdvance.lieDenominator_le_intrinsicHeight (B:=B) V
  have hd (z : B.X) (hz : V.highOrbitLoss z) (ha : IsAlgebraic ℚ (coord (G.f z))) :
      V.lossCost z ≤ A*(2+B.M.chartCost (ZilberPink.point z))^(t*(9*(r*r))) := by
    have hdef : Chow.DefinedOverAlgebraics B.M.chow {z} := by
      rw [←isClosed_singleton.closure_eq]
      apply hG.stable.closure_defined_of_algebraicPoint
      intro u hu
      rw [show u = z from hu]
      exact (hG.algebraicPoint_iff z).mpr ha
    rw [pow_mul]
    exact (V.lossCost_le_native hz).trans ((hA (ZilberPink.point z)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ht (ZilberPink.point z) hdef).1 _)))
  have hf := finite_poly_projection_of_comparison G V hG S hl A _ hd M e
  simpa only [Variation.highOrbitLoss,Variation.domain_point,Variation.exceptionalPoints,Set.mem_setOf_eq] using hf

end
end ZilberPink.ConjugateCount

/-!
## Polynomial projective height on smooth curves

Use the field generated by the ratios of coordinates. A height
bound polynomial in this degree passes to the parameter of a
finite projection by the monic equations for the chart.
-/

namespace ZilberPink.ConjugateCount

open Set Coordinates AffineLine Legendre.Factors PrimeChart.ArithmeticProjection PathCover
noncomputable section

variable {B : ModelObj} {F : Finset ℂ}

private theorem polynomial_chart (G : B.M.CurveProjection F) (hG : G.Arithmetic) (H : ℝ) (k : ℕ) :
    ∃ A e : ℕ, ∀ x, let v := B.M.chart G.j x
      coordinateHeights v (H*(coordinateDegree v:ℝ)^k) →
        IsAlgebraic ℚ (coord (G.f x)) ∧
        let p := minpoly ℚ (coord (G.f x))
        HeightAtMost p ((A*p.natDegree^e:ℕ)*Real.log 2) := by
  obtain ⟨C,D,hC⟩ := projection_height_degree G hG
  obtain ⟨b,hb⟩ := exists_nat_ge (H/Real.log 2)
  have hh : H ≤ (b:ℝ)*Real.log 2 := (div_le_iff₀ (Real.log_pos (by norm_num))).mp hb
  let e := B.n*k
  let A := C*(1+b*D^e)
  refine ⟨A,e,fun x hv => ?_⟩
  let v := B.M.chart G.j x
  let u := b*coordinateDegree v^k
  have hu : H*(coordinateDegree v:ℝ)^k ≤ (u:ℝ)*Real.log 2 := by
    unfold u
    rw [Nat.cast_mul,Nat.cast_pow,mul_right_comm]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  let d := (minpoly ℚ (coord (G.f x))).natDegree
  obtain ⟨ha,ht,hd⟩ := hC x u (fun i => ⟨(hv i).1,(hv i).2.mono hu⟩)
  have hu' : u ≤ b*D^e*d^e := calc
    u ≤ b*((D*d)^B.n)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _)
    _ = _ := by rw [←pow_mul,mul_pow,←mul_assoc]
  have h₁ : 1 ≤ d^e := one_le_pow₀ (minpoly.natDegree_pos ha.isIntegral)
  have hf : C*(1+u) ≤ A*d^e := calc
    _ ≤ C*(d^e+b*D^e*d^e) := Nat.mul_le_mul_left _ (Nat.add_le_add h₁ hu')
    _ = _ := by unfold A;ring
  exact ⟨ha,ht.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hf) (Real.log_nonneg (by norm_num)))⟩

/-- A finite-cover argument for an arbitrary variation. It is
enough to prove parameter finiteness on arithmetic curves carrying
the fundamental group. In dimension one they can be chosen cofinite. -/
theorem finite_projective_of_projections {r : ℕ} (V : Variation B.M r)
    (hB : B.M.StableOverAlgebraics) (hd : sdim (whole B.X) ≤ 1)
    (h : ∀ (A : B.M.SurjectiveCurve), A.proj.Arithmetic → ∀ M e : ℕ,
      {x : A.C.X | x ∈ (V.pullback A.regular).exceptionalPoints ∧
        IsAlgebraic ℚ (coord (A.proj.f x)) ∧
        let p := minpoly ℚ (coord (A.proj.f x))
        HeightAtMost p ((M*p.natDegree^e:ℕ)*Real.log 2)}.Finite) (H : ℝ) (k : ℕ) :
    {x | x ∈ locus V.data.numerical ∧ ProjectiveHeightAtMost B x (H*(projectiveDegree B x:ℝ)^k)}.Finite := by
  classical
  rw [V.locus_numerical_curve hd (B.smooth.2.analyticCover B.M.classicallyConnected)]
  rcases subsingleton_or_nontrivial B.X with hX|hX
  · letI := hX
    exact Set.toFinite _
  letI := hX
  obtain ⟨d,F,hF⟩ := hB.exists_coverProjection
  cases d with
  | zero =>
    obtain ⟨x,y,hxy⟩ := exists_pair_ne B.X
    exact (hxy ((B.M.subsingleton_of_coverProjection_zero F).elim x y)).elim
  | succ d =>
    obtain ⟨L,hL⟩ := exists_arithmetic_affineSlice F.ne_zero
    haveI := F.irreducible_slice L
    let C : ModelObj := ⟨F.slice L,B.n,F.model L,(F.curve L).smooth.smooth⟩
    obtain ⟨w,hw⟩ := F.loops_slice L B.smooth
    have hg := F.coordinates L
    let A : B.M.SurjectiveCurve := ⟨C,L.P,F.curve L,Subtype.val,hg.regular,w,hw⟩
    have ha : A.proj.Arithmetic := hF.curve hL
    obtain ⟨M,e,he⟩ := polynomial_chart A.proj ha H k
    have hf := h A ha M e
    rw [V.exceptionalPoints_surjectiveCurve B.smooth A ((V.period_le_sdim _).trans hd)] at hf
    have hc := ProjectiveModel.SurjectiveCurve.cofinite_of_embedding B.M A hd hg.isEmbedding.injective
      hg.isLocallyClosed_range
    apply ((hf.image A.f).union hc).subset
    rintro y ⟨hy,ht⟩
    by_cases hz : y ∈ range A.f
    · obtain ⟨z,rfl⟩ := hz
      refine .inl ⟨z,⟨hy,he z ?_⟩,rfl⟩
      have hj : B.M.rep (A.f z) F.j ≠ 0 := (hg.chart_ne_iff z F.j).mpr (A.proj.coord_ne z)
      rw [projectiveDegree_eq_chart _ hj] at ht
      have hv := ht.coordinates F.j
      change coordinateHeights ((F.model L).chart F.j z) (H*(coordinateDegree ((F.model L).chart F.j z):ℝ)^k)
      rwa [← hg.chart_eq]
    exact .inr hz

/-- Finiteness at height polynomial in the degree of the point. -/
theorem finite_elliptic_polynomial_height (hB : B.M.StableOverAlgebraics)
    (hd : sdim (whole B.X) ≤ 1) {n : ℕ} {W : Fin n → Variation B.M 2} (h : ∀ i, (W i).IsElliptic)
    (H : ℝ) (k : ℕ) :
    {x | x ∈ locus (ellipticSum h).V.data.numerical ∧
      ProjectiveHeightAtMost B x (H*(projectiveDegree B x:ℝ)^k)}.Finite := by
  apply finite_projective_of_projections (ellipticSum h).V hB hd _ H k
  intro A hA M e
  let U := fun i => (W i).pullback A.regular
  have hU : ∀ i, (U i).IsElliptic := h
  have he : ellipticSum hU = WeightedVariation.pullback A.regular (ellipticSum h) := by
    unfold ellipticSum joint
    rw [WeightedVariation.pullback_sum,List.map_ofFn]
    rfl
  have hf := finite_elliptic_poly_projection A.proj hA hU M e
  rwa [he] at hf

end

noncomputable section
open Set Coordinates Legendre.Factors
variable {B : ModelObj}
/-- Transfer by pointwise representations from the elliptic sum. -/
theorem finite_represented_polynomial_height (hB : B.M.StableOverAlgebraics)
    (hd : sdim (whole B.X) ≤ 1) {n r : ℕ} {W : Fin n → Variation B.M 2}
    (h : ∀ i, (W i).IsElliptic) (V : Variation B.M r)
    (hv : ¬ IsMeagre (B.M.value ⁻¹' {x | (ellipticSum h).V.RepresentsAt V x}))
    (H : ℝ) (k : ℕ) :
    {x | x ∈ locus V.data.numerical ∧ ProjectiveHeightAtMost B x (H*(projectiveDegree B x:ℝ)^k)}.Finite := by
  let U := (ellipticSum h).V
  have ht : optima V.data.e univ ⊆ optima U.data.e univ :=
    Variation.optima_subset_of_nonmeagre_representations hv univ
  rw [V.optima_curve_eq_insert_numerical B.smooth hd,U.optima_curve_eq_insert_numerical B.smooth hd] at ht
  apply (finite_elliptic_polynomial_height hB hd h H k).subset
  rintro x ⟨hx,hh⟩
  obtain ⟨Y,hY,hx'⟩ := Set.mem_iUnion₂.mp hx
  rcases ht (.inr hY) with he|hy
  · rw [he] at hY
    exact (lt_irrefl _ hY.2).elim
  exact ⟨Set.mem_iUnion₂.mpr ⟨Y,hy,hx'⟩,hh⟩

end
end ZilberPink.ConjugateCount

/-!
## Absolute height and degree on the punctured affine line
-/

namespace ZilberPink.ConjugateCount

open Set Coordinates AffineLine Legendre.Factors
open scoped NumberField
noncomputable section

variable {F : Finset ℂ}

theorem degree_line (x : Space F) (hx : IsAlgebraic ℚ (coord x)) :
    projectiveDegree (LineProduct.base F) x = (minpoly ℚ (coord x)).natDegree := by
  have h : projectiveDegree (LineProduct.base F) x = coordinateDegree ((model F).chart 0 x) :=
    projectiveDegree_eq_chart (B:=LineProduct.base F) x (j:=0) (by simp)
  have he : IntermediateField.adjoin ℚ (range ![1,coord x]) = IntermediateField.adjoin ℚ {coord x} := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact (IntermediateField.adjoin ℚ {coord x}).one_mem
      exact IntermediateField.subset_adjoin _ _ (mem_singleton _)
    apply IntermediateField.adjoin_simple_le_iff.mpr
    exact IntermediateField.subset_adjoin _ _ (mem_range_self 1)
  rw [h,chart_zero,coordinateDegree,he,IntermediateField.adjoin.finrank hx.isIntegral]

theorem projectiveHeight_line (x : Space F) (H : ℝ) :
    ProjectiveHeightAtMost (LineProduct.base F) x H ↔
      IsAlgebraic ℚ (coord x) ∧ HeightAtMost (minpoly ℚ (coord x)) H := by
  constructor
  · intro h
    have hx : coordinateHeights ((model F).chart 0 x) H := h.coordinates 0
    rw [chart_zero] at hx
    exact hx 1
  rintro ⟨hx,hh⟩
  let K := IntermediateField.adjoin ℚ {coord x}
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  have : NumberField K := NumberField.of_module_finite ℚ K
  let t : K := ⟨coord x,IntermediateField.subset_adjoin _ _ (mem_singleton _)⟩
  refine ⟨K,inferInstance,inferInstance,algebraMap K ℂ,![1,t],1,one_ne_zero,?_,?_⟩
  · intro i
    change ![1,coord x] i = 1 * algebraMap K ℂ (![1,t] i)
    fin_cases i <;> simp [t]
  rw [Height.logHeight_swap,← Height.logHeight₁_eq_logHeight]
  exact hh.root (minpoly.irreducible hx.isIntegral) (isRoot_of_eval t (minpoly.aeval ℚ (coord x)))

/-- A constant height bound is the case of exponent zero. -/
theorem finite_elliptic_sum (hF : ∀ z ∈ F, IsAlgebraic ℚ z) {k : ℕ}
    {W : Fin k → Variation (model F) 2} (h : ∀ i, (W i).IsElliptic) (H : ℝ) :
    {x : Space F | (ellipticSum h).V.pointOrbitRank x + 2 ≤
      (ellipticSum h).V.data.a (whole (Space F)) ∧
      IsAlgebraic ℚ (coord x) ∧ HeightAtMost (minpoly ℚ (coord x)) H}.Finite := by
  have hd := (sdim_whole F).le
  have hM := stable_of_algebraic hF
  let V := (ellipticSum h).V
  apply (finite_elliptic_polynomial_height (B:=LineProduct.base F) hM hd h H 0).subset
  rintro x ⟨hx,hx'⟩
  refine ⟨?_,?_⟩
  · change x ∈ locus V.data.numerical
    rwa [V.locus_numerical_curve hd (analyticCover F (whole (Space F)))]
  simpa using (projectiveHeight_line x H).mpr hx'

end

/-!
## The remaining height problem for moving elliptic sums
-/

noncomputable section

open Set Coordinates AffineLine Legendre.Factors

variable {F : Finset ℂ} {k : ℕ} {W : Fin k → Variation (model F) 2}

private theorem moving_specials (hF : ∀ z ∈ F, IsAlgebraic ℚ z) (h : ∀ i, (W i).IsElliptic)
    (hm : ∀ i, 0 < (W i).data.p (whole (Space F))) :
    (ellipticSum h).V.ArithmeticSpecials (B:=LineProduct.base F) := by
  have hM := stable_of_algebraic hF
  have ha : EllipticField.AlgebraicLines (LineProduct.base F) := by
    intro x y hx _
    apply Relation.ReflTransGen.single
    refine ⟨F,x,y,id,hF,?_,(model F).regular_id,rfl,rfl⟩
    simpa using hM.chart_algebraic hx (j:=0) (by simp) 1
  exact (EllipticField.Blocks.ellipticSum (hb:=hM) ha h hm).arithmeticSpecials

private theorem finite_height {S : Set (Space F)} (hs : S.Finite)
    (ha : ∀ x ∈ S, IsAlgebraic ℚ (coord x)) :
    ∃ H : ℝ, ∀ x ∈ S, HeightAtMost (minpoly ℚ (coord x)) H := by
  classical
  have he (x : S) : ∃ H : ℝ, HeightAtMost (minpoly ℚ (coord x.val)) H := by
    let p := minpoly ℚ (coord x.val)
    have hp : Irreducible p := minpoly.irreducible (ha x.val x.property).isIntegral
    letI : Fact (Irreducible p) := ⟨hp⟩
    letI := Module.Finite.of_basis (AdjoinRoot.powerBasisAux hp.ne_zero)
    letI : NumberField (AdjoinRoot p) := NumberField.of_module_finite ℚ _
    refine ⟨_,AdjoinRoot p,inferInstance,inferInstance,AdjoinRoot.root p,?_,le_rfl⟩
    rw [Polynomial.IsRoot,Polynomial.eval_map]
    exact AdjoinRoot.eval₂_root p
  choose H hH using he
  letI := hs.fintype
  obtain ⟨b,hb⟩ := (Set.finite_range H).bddAbove
  refine ⟨b,fun x hx => ?_⟩
  obtain ⟨K,hK,hN,w,hw,hle⟩ := hH ⟨x,hx⟩
  exact ⟨K,hK,hN,w,hw,hle.trans (hb (mem_range_self _))⟩

/-- If all elliptic summands have positive period dimension, the
exceptional points are algebraic and the curve locus conclusion
is equivalent to a uniform bound on their Weil height. The bound
on the entire exceptional locus is not proved here. -/
theorem moving_elliptic_iff_height (hF : ∀ z ∈ F, IsAlgebraic ℚ z)
    (h : ∀ i, (W i).IsElliptic) (hm : ∀ i, 0 < (W i).data.p (whole (Space F)))
    (z : Space F) {A : Set (Space F)} (hA : IsClosed A) :
    (ellipticSum h).V.ImageLocusConclusion z A ↔
      ∃ H : ℝ, ∀ x : Space F, (ellipticSum h).V.pointOrbitRank x + 2 ≤
        (ellipticSum h).V.data.a (whole (Space F)) → HeightAtMost (minpoly ℚ (coord x)) H := by
  let V := (ellipticSum h).V
  have hd := (sdim_whole F).le
  have hc := analyticCover F (whole (Space F))
  have ha (x : Space F) (hx : V.pointOrbitRank x + 2 ≤ V.data.a (whole (Space F))) :
      IsAlgebraic ℚ (coord x) := by
    apply (singleton_defined_iff (stable_of_algebraic hF) x).mp
    exact moving_specials hF h hm (ZilberPink.point x) ((V.point_numerical_iff_curve hd hc x).mpr hx).1
  rw [(ellipticSum h).V.imageConclusion_curve_iff hd hc z hA]
  constructor
  · exact fun hf => finite_height hf ha
  rintro ⟨H,hH⟩
  exact (finite_elliptic_sum hF h H).subset fun x hx => ⟨hx,ha x hx,hH x hx⟩

end

end ZilberPink.ConjugateCount

namespace ZilberPink.ConjugateCount
open Set Coordinates AffineLine Legendre.Factors
noncomputable section
variable {F : Finset ℂ}

/-- With positive period dimension in each summand, the entire
curve locus conclusion is equivalent to a polynomial height
bound in the degree. This bound is not asserted. -/
theorem moving_elliptic_iff_polynomial_height (hF : ∀ z ∈ F, IsAlgebraic ℚ z) {k : ℕ}
    {W : Fin k → Variation (model F) 2} (h : ∀ i, (W i).IsElliptic)
    (hm : ∀ i, 0 < (W i).data.p (whole (Space F)))
    (z : Space F) {A : Set (Space F)} (hA : IsClosed A) :
    (ellipticSum h).V.ImageLocusConclusion z A ↔ ∃ (H : ℝ) (e : ℕ),
      ∀ x ∈ (ellipticSum h).V.exceptionalPoints, let p := minpoly ℚ (coord x)
        HeightAtMost p (H*(p.natDegree:ℝ)^e) := by
  constructor
  · intro h'
    obtain ⟨H,hH⟩ := (moving_elliptic_iff_height hF h hm z hA).mp h'
    exact ⟨H,0,fun x hx => by simpa using hH x hx⟩
  rintro ⟨H,e,hH⟩
  let V := (ellipticSum h).V
  have hd := (sdim_whole F).le
  have hv := analyticCover F (whole (Space F))
  have hM := stable_of_algebraic hF
  have hs := moving_specials hF h hm
  have hf := finite_elliptic_polynomial_height (B:=LineProduct.base F) hM hd h H e
  apply (V.imageConclusion_curve_iff hd hv z hA).mpr
  apply hf.subset
  intro x hx
  have ha' : IsAlgebraic ℚ (coord x) := (singleton_defined_iff hM x).mp
    (hs (ZilberPink.point x) ((V.point_numerical_iff_curve hd hv x).mpr hx).1)
  refine ⟨?_,(projectiveHeight_line x _).mpr ⟨ha',?_⟩⟩
  · change x ∈ locus V.data.numerical
    rwa [V.locus_numerical_curve hd hv]
  rw [degree_line x ha']
  exact hH x hx

end
end ZilberPink.ConjugateCount
