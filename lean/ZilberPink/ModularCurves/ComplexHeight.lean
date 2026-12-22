import ZilberPink.CommonPole.Fixed

/-!
# Polynomial height on complex curves

Where two regular scalar values are algebraic, the degree and height of
either are controlled by those of the other off a finite exceptional
set. No field of definition for the underlying curve is required.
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

variable {B : ModelObj} {P Q : Finset ℂ} {f : B.X → Space P} {g : B.X → Space Q}

/-- Transfer a polynomial degree bound for the height between two
nonconstant scalar functions where both values are algebraic. -/
theorem polyHeight_transfer (hd : sdim (whole B.X) ≤ 1)
    (hf : B.M.RegularInCharts (model P) f)
    (hg : B.M.RegularInCharts (model Q) g)
    (hm : ∀ v, {x | coord (f x) = v}.Finite)
    (hn : ∀ v, {x | coord (g x) = v}.Finite) (H : ℝ) (k : ℕ) :
    ∃ (M : ℝ) (E : Set B.X), E.Finite ∧ ∀ x ∉ E, polyHeight H k (coord (g x)) →
      IsAlgebraic ℚ (coord (f x)) → polyHeight M k (coord (f x)) := by
  obtain ⟨C,E,hE,hC⟩ := curve_scalar_cost hf hg hd hn
  obtain ⟨D,F,hF,hD⟩ := curve_scalar_cost hg hf hd hm
  obtain ⟨b,hb⟩ := exists_nat_ge (H/Real.log 2)
  have hh : H ≤ (b:ℝ)*Real.log 2 := (div_le_iff₀ (Real.log_pos (by norm_num))).mp hb
  let d := Module.finrank ℚ Gaussian.field
  let M := C*(1+b*(D*d)^k)
  refine ⟨(M:ℝ)*Real.log 2,E ∪ F,hE.union hF,fun x hx ht ha => ?_⟩
  let z := coord (f x)
  let v := coord (g x)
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
  refine ⟨ha,hz.mono ?_⟩
  have he := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₂) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  rw [Nat.cast_mul (α:=ℝ) M,Nat.cast_pow,mul_right_comm (M:ℝ)] at he
  exact he

private theorem nonconstant_comp {S : ModelObj} {φ : S.X → B.X} (hφ : S.M.RegularInCharts B.M φ)
    {Y : Subvariety S.X} (hg : B.M.RegularInCharts (model Q) g)
    (hn : ¬∃ v, ∀ x ∈ (hφ.imageClosure Y : Set B.X), coord (g x) = v) :
    ¬∃ v, ∀ x ∈ (Y : Set S.X), coord ((g ∘ φ) x) = v := by
  rintro ⟨v,hv⟩
  obtain ⟨x,hx⟩ := Y.isIrreducible.nonempty
  letI := (model Q).t1
  have hh : (hφ.imageClosure Y : Set B.X) ⊆ g ⁻¹' {g (φ x)} := by
    apply closure_minimal _ (isClosed_singleton.preimage hg.continuous)
    rintro _ ⟨y,hy,rfl⟩
    exact coord_injective ((hv y hy).trans (hv x hx).symm)
  exact hn ⟨_,fun y hy => congrArg coord (hh hy)⟩

/-- The comparison on a possibly singular irreducible curve. -/
theorem polyHeight_on_curve {Y : Subvariety B.X} (hd : sdim Y ≤ 1)
    (hf : B.M.RegularInCharts (model P) f) (hg : B.M.RegularInCharts (model Q) g)
    (hm : ¬∃ v, ∀ x ∈ (Y : Set B.X), coord (f x) = v)
    (hn : ¬∃ v, ∀ x ∈ (Y : Set B.X), coord (g x) = v) (H : ℝ) (k : ℕ) :
    ∃ (M : ℝ) (E : Set B.X), E.Finite ∧ ∀ x ∈ (Y : Set B.X), x ∉ E → polyHeight H k (coord (g x)) →
      IsAlgebraic ℚ (coord (f x)) → polyHeight M k (coord (f x)) := by
  obtain ⟨L⟩ := B.exists_smoothPiece Y
  have hr : L.regular.imageClosure (whole L.B.X) = Y := by
    apply SetLike.coe_injective
    change closure (L.val '' univ) = _
    rw [image_univ,L.closure_range]
  have hp : sdim (whole L.B.X) ≤ 1 := by
    rw [←L.regular.sdim_imageClosure_eq_of_injOn _ L.embedding.injective.injOn,hr]
    exact hd
  have hc : ((Y : Set B.X) ∩ L.Uᶜ).Finite := by
    apply B.M.finite_proper_curve hd (Y.isClosed.inter L.isOpen.isClosed_compl) inter_subset_left
    obtain ⟨x,hx,hy⟩ := L.nonempty
    exact fun h => (h hy).2 hx
  have hm' := nonconstant_comp (Y:=whole L.B.X) L.regular hf (hr.symm ▸ hm)
  have hn' := nonconstant_comp (Y:=whole L.B.X) L.regular hg (hr.symm ▸ hn)
  obtain ⟨M,E,hE,ht⟩ := polyHeight_transfer hp (hf.comp L.regular) (hg.comp L.regular)
    (scalar_finite_fiber (hf.comp L.regular) hp (by rintro ⟨v,hv⟩;exact hm' ⟨v,fun x _ => hv x⟩))
    (scalar_finite_fiber (hg.comp L.regular) hp (by rintro ⟨v,hv⟩;exact hn' ⟨v,fun x _ => hv x⟩)) H k
  refine ⟨M,L.val '' E ∪ ((Y : Set B.X) ∩ L.Uᶜ),(hE.image _).union hc,fun x hx he => ?_⟩
  obtain ⟨t,rfl⟩ := L.range_val.symm.subset ⟨by_contra fun h => he (.inr ⟨hx,h⟩),hx⟩
  exact ht t fun h => he (.inl (mem_image_of_mem L.val h))

open Legendre Legendre.ModularValuation Legendre.DisjointCusp Legendre.TriangleCusp ModelObj

/-- Along an arithmetic modular curve each strict loss of orbit rank
has algebraic invariants. Otherwise the point's arithmetic envelope
exhausts the curve, which contradicts preservation of rank. -/
theorem algebraic_invariant_below {n : ℕ} {Y : Subvariety (power n).X} (hd : sdim Y ≤ 1)
    (ha : Chow.DefinedOverAlgebraics (power n).M.chow (Y : Set (power n).X))
    {x : (power n).X} (hx : x ∈ below (TriangleCusp.joint n).V Y) (i : Fin n) :
    IsAlgebraic ℚ (js (origin.slot line n) x i) := by
  let hB := DisjointCusp.stable n
  let V := (TriangleCusp.joint n).V
  letI := (power n).M.t1
  let X := ZilberPink.point x
  have hs : V.ArithmeticSpecials (B:= power n) := standard_power_arithmeticSpecials origin n origin_stable
  have he : V.data.a (hB.envelope X) = V.pointOrbitRank x :=
    (hs.domain_envelope hB X).trans (V.domain_point x)
  have hl : hB.envelope X < Y := by
    apply lt_of_le_of_ne (hB.envelope_le ha (singleton_subset_iff.mpr hx.1))
    intro eq
    rw [eq] at he
    have hh : V.pointOrbitRank x < V.data.a Y - sdim Y := hx.2
    have hn : 0 ≤ sdim Y := Int.natCast_nonneg _
    omega
  have heq : hB.envelope X = X := by
    by_contra hn
    have ht := sdim_strictMono (power n).smooth.1 hl
    have hu := sdim_strictMono (power n).smooth.1 (lt_of_le_of_ne (hB.le_envelope X) (Ne.symm hn))
    have hz : 0 ≤ sdim X := Int.natCast_nonneg _
    omega
  exact algebraic_of_constant_invariant ((hB.envelope_eq_iff X).mp heq)
    (i:=i) (fun y hy => congrArg (fun z => js (origin.slot line n) z i) (show y = x from hy))

/-- Pull back the arithmetic height theorem through an arbitrary complex
map with arithmetic image closure and a moving invariant. -/
private theorem finite_height_preimage {n : ℕ} {Y : Subvariety B.X} (hd : sdim Y ≤ 1)
    (hg : B.M.RegularInCharts (model Q) g)
    (hn : ¬∃ v, ∀ x ∈ (Y : Set B.X), coord (g x) = v)
    {φ : B.X → (power n).X} (hφ : B.M.RegularInCharts (power n).M φ)
    (ha : Chow.DefinedOverAlgebraics (power n).M.chow (hφ.imageClosure Y : Set (power n).X))
    {i : Fin n} (hi : ¬ConstantSlot (hφ.imageClosure Y) i) (H : ℝ) (k : ℕ) :
    {x ∈ (Y : Set B.X) | φ x ∈ below (TriangleCusp.joint n).V (hφ.imageClosure Y) ∧
      polyHeight H k (coord (g x))}.Finite := by
  let C := hφ.imageClosure Y
  have hc := (hφ.sdim_imageClosure_le Y).trans hd
  let hr := regular_jMap.comp (origin.slot_regular line n i)
  have hm := nonconstant_comp (Y:=Y) hφ hr hi
  obtain ⟨M,E,hE,hM⟩ := polyHeight_on_curve hd (hr.comp hφ) hg hm hn H k
  have ht := finite_invariant_below hc ha hi M k
  have hf (z : (power n).X) : ((Y : Set B.X) ∩ φ ⁻¹' {z}).Finite := by
    letI := (power n).M.t1
    apply B.M.finite_proper_curve hd (Y.isClosed.inter (isClosed_singleton.preimage hφ.continuous))
      inter_subset_left
    intro h
    apply hm
    exact ⟨js (origin.slot line n) z i,fun x hx =>
      congrArg (fun y => js (origin.slot line n) y i) (h hx).2⟩
  apply (hE.union (ht.biUnion (fun z _ => hf z))).subset
  rintro x ⟨hx,hh,hp⟩
  by_cases he : x ∈ E
  · exact Or.inl he
  have hv := hM x hx he hp (algebraic_invariant_below hc ha hh i)
  exact Or.inr (mem_iUnion₂.mpr ⟨φ x,⟨hh,hv⟩,hx,rfl⟩)

/-- Use the rank-loss witnesses in three or four independent slots.
The height cutoff is only needed on the arithmetic all-moving projections. -/
private theorem finite_scalar_decomposed {I : Type} [Finite I] {Y : Subvariety B.X} (hd : sdim Y ≤ 1)
    {f : I → B.X → Space twice} {W : WeightedVariation B.M 1}
    (P : Parameters W (values f)) (hf : ∀ i, B.M.RegularInCharts line.M (f i))
    (hg : B.M.RegularInCharts (model Q) g) (hn : ¬∃ v, ∀ x ∈ (Y : Set B.X), coord (g x) = v)
    (H : ℝ) (k : ℕ) :
    {x ∈ below W.V Y | polyHeight H k (coord (g x))}.Finite := by
  classical
  by_cases hd' : sdim Y = 1
  swap
  · exact ((curve_iff W.V Y hd).mp (finite_of_dim_lt_one _ (by omega))).subset fun _ h => h.1
  by_cases ha : W.V.data.a Y ≤ 2
  · exact ((curve_iff W.V Y hd).mp (P.finite_optima_of_domain_le_two hf ha)).subset fun _ h => h.1
  obtain ⟨x,hx,hh⟩ := (W.V.domain_isGreatest Y).1
  rw [P.rank] at hh
  let T (l : ℕ) := {e : Fin l → I // Free (values f x ∘ e)}
  let L := fun y => polyHeight H k (coord (g y))
  have hA (e : T 3) : {y ∈ (Y : Set B.X) | Low (values f y ∘ e.val) ∧ L y}.Finite := by
    let a := select_regular hf e.val
    let C := a.imageClosure Y
    have hr := select_full Y hf e.val ⟨x,hx,e.property⟩
    have hc : sdim C ≤ 1 := (a.sdim_imageClosure_le Y).trans hd
    have hl : {z ∈ (C : Set (power 3).X) | Low (values (origin.slot line 3) z)} ⊆
        below (TriangleCusp.joint 3).V C := by
      rintro z ⟨hz,ht⟩
      have h := ht.rank
      refine ⟨hz,?_⟩
      rw [Variation.source_defect_sdim,hr,rank_ordinary]
      omega
    by_cases hm : Chow.DefinedOverAlgebraics (power 3).M.chow (C : Set (power 3).X) ∧ AllMoving C
    · apply (finite_height_preimage hd hg hn a hm.1 (hm.2 0) H k).subset
      rintro y ⟨hy,hu,hv⟩
      exact ⟨hy,hl ⟨subset_closure ⟨y,hy,rfl⟩,by rwa [select_values]⟩,hv⟩
    have ht : (optima (TriangleCusp.joint 3).V.data.e (inside (C : Set (power 3).X))).Finite := by
      by_cases hp : Chow.DefinedOverAlgebraics (power 3).M.chow (C : Set (power 3).X)
      · exact FixedSlots.finite_three hc hp hr (fun h => hm ⟨hp,h⟩)
      exact cube_finite_nonarithmetic C hp
    have hu : ¬Low (values f x ∘ e.val) := by
      intro h
      have h' := h.rank
      rw [e.property.rank,Nat.card_fin] at h'
      omega
    exact (finite_selected Y hf e.val hd ⟨x,hx,hu⟩ (((curve_iff _ C hc).mp ht).subset hl)).subset
      fun _ h => ⟨h.1,h.2.1⟩
  have hB (e : T 4) : {y ∈ (Y : Set B.X) | TwoPairs (values f y ∘ e.val) ∧ L y}.Finite := by
    let a := select_regular hf e.val
    let C := a.imageClosure Y
    have hr := select_full Y hf e.val ⟨x,hx,e.property⟩
    have hc : sdim C ≤ 1 := (a.sdim_imageClosure_le Y).trans hd
    by_cases hm : Chow.DefinedOverAlgebraics (power 4).M.chow (C : Set (power 4).X) ∧ AllMoving C
    · apply (finite_height_preimage hd hg hn a hm.1 (hm.2 0) H k).subset
      rintro y ⟨hy,hu,hv⟩
      refine ⟨hy,⟨subset_closure ⟨y,hy,rfl⟩,?_⟩,hv⟩
      have h := hu.rank
      rw [Variation.source_defect_sdim,hr,rank_ordinary,select_values]
      change ((parameterClasses (values f y ∘ e.val)).ncard:ℤ) < 4 - sdim C
      omega
    have ht : (coincidences C).Finite := by
      by_cases hp : Chow.DefinedOverAlgebraics (power 4).M.chow (C : Set (power 4).X)
      · exact FixedSlots.finite_pairs hc hp hr (fun h => hm ⟨hp,h⟩)
      exact finite_pairs_nonarithmetic hc hr hp
    exact (finite_selected Y hf e.val hd ⟨x,hx,fun h => e.property.2 0 1 (by decide) h.1⟩ ht).subset
      fun _ h => ⟨h.1,h.2.1⟩
  refine ((finite_iUnion hA).union (finite_iUnion hB)).subset ?_
  rintro y ⟨⟨hy,ht⟩,hp⟩
  rw [P.rank,Variation.source_defect_sdim,hd'] at ht
  rcases exists_witness (u:=values f x) (v:=values f y) (by omega) (by omega) with ⟨e,h,l⟩ | ⟨e,h,l⟩
  · exact Or.inl (mem_iUnion.mpr ⟨⟨e,h⟩,hy,l,hp⟩)
  exact Or.inr (mem_iUnion.mpr ⟨⟨e,h⟩,hy,l,hp⟩)

/-- A bound for one regular scalar suffices on any complex curve
with an elliptic presentation of its pointwise orbit ranks. -/
theorem finite_scalar_modular {Y : Subvariety B.X} (hd : sdim Y ≤ 1)
    {n r : ℕ} (V : Variation B.M r) (U : Fin n → UpperCharts B.M)
    (hr : ∀ x, V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    (hg : B.M.RegularInCharts (model Q) g) (hn : ¬∃ v, ∀ x ∈ (Y : Set B.X), coord (g x) = v)
    (H : ℝ) (k : ℕ) :
    {x ∈ below V Y | polyHeight H k (coord (g x))}.Finite := by
  let T := B.power line n
  let p := B.param line n
  let hp := B.param_regular line n
  let A := modularLifts U ∩ p ⁻¹' (Y : Set B.X)
  have hA : IsClosed A := (isClosed_modularLifts U).inter (Y.isClosed.preimage hp.continuous)
  let W := B.joint line standard n
  let P : Parameters W (values (B.slot line n)) := {
    avoids := fun _ _ => coord_notMem _
    factors := fun t => ((standardParameters.power B line n).factors t).reindex (fun i => (i,0))
      (by rintro ⟨i,j⟩;exact ⟨i,Prod.ext rfl (Subsingleton.elim ..)⟩) (fun _ => rfl) }
  have hw (t : T.X) (ht : t ∈ A) : V.pointOrbitRank (p t) = W.V.pointOrbitRank t := by
    let x := p t
    let u := values (B.slot line n) t
    have hu (i) : u i ∉ twice := coord_notMem _
    have hv (i) : 0 < (periods u i).im := (Patch.pick _).positive_value (PlaneGraph.mem_pick (hu i))
    have hj (i) : Delta.J ((U i).value x x) = Delta.J (periods u i) :=
      add_right_cancel ((ht.1 i).trans (Delta.J_patch _ (PlaneGraph.mem_pick (hu i))).symm)
    have hh := classes_eq_of_J_eq (fun i => (U i).pos x x ((U i).covers x)) hv hj
    rw [hr x,hh,classes_periods u hu,P.rank]
  let E := {x ∈ below V Y | polyHeight H k (coord (g x))}
  have hc (Z : Subvariety T.X) (hZ : (Z : Set T.X) ⊆ A) : (E ∩ p '' (Z : Set T.X)).Finite := by
    have hl : hp.imageClosure Z ≤ Y :=
      closure_minimal (image_subset_iff.mpr (hZ.trans inter_subset_right)) Y.isClosed
    by_cases hy : hp.imageClosure Z = Y
    swap
    · exact (B.M.finite_proper_curve hd (hp.imageClosure Z).isClosed hl
        (lt_of_le_of_ne hl hy).not_ge).subset (fun _ h => subset_closure h.2)
    have he := hp.domain_imageClosure_of_ranks (V:=V) (W:=W.V) B.smooth (Z:=Z) (fun t ht => hw t (hZ ht))
    have hz := hp.dimension_of_finite_fiberIn Z (fun x => (finite_modularLift U x).subset
      (fun _ h => ⟨(hZ h.1).1,h.2⟩))
    rw [hy] at he hz
    have hnc := nonconstant_comp (Y:=Z) hp hg (hy.symm ▸ hn)
    have ht := finite_scalar_decomposed (B:=T) (hz ▸ hd) P (B.slot_regular line n) (hg.comp hp) hnc H k
    apply (ht.image p).subset
    rintro _ ⟨⟨⟨_,hx⟩,hv⟩,t,ht',rfl⟩
    rw [hw t (hZ ht'),Variation.source_defect_sdim,he,hz] at hx
    exact ⟨t,⟨⟨ht',hx⟩,hv⟩,rfl⟩
  letI := T.M.noetherian
  obtain ⟨S,hS,hcl,hir,he⟩ := TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hA
  have ht (F : Set T.X) (h : F ∈ S) : (E ∩ p '' F).Finite :=
    hc ⟨F,hir F h,hcl F h⟩ (he.symm ▸ subset_sUnion_of_mem h)
  apply (hS.biUnion ht).subset
  intro x hx
  obtain ⟨t,ht',rfl⟩ := exists_modularLift U x
  have hh : t ∈ A := ⟨ht',hx.1.1⟩
  rw [he] at hh
  obtain ⟨F,hF,ht''⟩ := hh
  exact mem_iUnion₂.mpr ⟨F,hF,hx,t,ht'',rfl⟩

/-- Finiteness on an arbitrary irreducible complex curve in a smooth
base, for polynomial Weil height in one nonconstant regular scalar.
The elliptic variations, the model, the input curve and the scalar
map may all be defined over the complex numbers. -/
theorem finite_scalar_below_complex {Y : Subvariety B.X} (hd : sdim Y ≤ 1)
    {n : ℕ} {W : Fin n → Variation B.M 2} (h : ∀ i, (W i).IsElliptic)
    (hg : B.M.RegularInCharts (model Q) g) (hn : ¬∃ v, ∀ x ∈ (Y : Set B.X), coord (g x) = v)
    (H : ℝ) (k : ℕ) :
    {x ∈ below (ellipticSum h).V Y | polyHeight H k (coord (g x))}.Finite := by
  obtain ⟨U,hr⟩ := ellipticSum_presentation h B.smooth
  exact finite_scalar_modular hd _ U hr hg hn H k

end
end ZilberPink.ConjugateCount

/-!
# Height polynomial in projective degree on a complex curve

On a dense smooth open, work in one projective chart. Some moving
coordinate has degree large enough to control the degree of the whole
point. Its choice may vary with the point. Apply the scalar theorem
once for each moving coordinate.
-/

namespace ZilberPink.ConjugateCount

open Set Coordinates Precision AffineLine Legendre.Factors Legendre.DisjointCusp
open scoped NumberField
noncomputable section

private theorem degree_le_pow {n d : ℕ} (hn : 0 < n) {x : Vec n} {H : ℝ}
    (h : coordinateHeights x H) (hd : ∀ i, (minpoly ℚ (x i)).natDegree ≤ d) :
    coordinateDegree x ≤ (Module.finrank ℚ Gaussian.field*d)^n := by
  obtain ⟨m,hm⟩ := exists_nat_ge (H/Real.log 2)
  have hm' := (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp hm
  have ht (i) := root_cost (minpoly.irreducible (h i).1.isIntegral) (minpoly.aeval ℚ (x i))
    ((h i).2.mono hm')
  obtain ⟨J,hJ,_,hj,hD,_⟩ := Locus.ArithmeticCost.of_coordinates hn
    (fun i => (ht i).mono (Nat.mul_le_mul_left _ (hd i)) le_rfl)
  letI := hJ
  have hj' : IntermediateField.adjoin ℚ (range x) ≤ J :=
    IntermediateField.adjoin_le_iff.mpr (range_subset_iff.mpr hj)
  exact (IntermediateField.finrank_le_of_le_right hj').trans hD

variable {B : ModelObj} {j : Fin B.n}

private theorem coord_regular (hj : ∀ x, B.M.rep x j ≠ 0) (i : Fin B.n) :
    B.M.RegularInCharts (model ∅) (fun x => of (B.M.chart j x i) (by simp)) := by
  intro x
  refine ⟨univ,j,0,![1,MvPolynomial.X i],fun _ => 1,isOpen_univ,mem_univ _,?_⟩
  intro y _
  refine ⟨hj y,one_ne_zero,?_⟩
  intro l
  fin_cases l <;> simp [AffineLine.chart_zero]

private theorem finite_height_chart (hd : sdim (whole B.X) ≤ 1)
    (hj : ∀ x, B.M.rep x j ≠ 0)
    {n : ℕ} {W : Fin n → Variation B.M 2} (h : ∀ i, (W i).IsElliptic)
    (H : ℝ) (k : ℕ) :
    {x ∈ below (ellipticSum h).V (whole B.X) |
      coordinateHeights (B.M.chart j x) (H*(coordinateDegree (B.M.chart j x):ℝ)^k)}.Finite := by
  classical
  rcases subsingleton_or_nontrivial B.X with hX | hX
  · letI := hX
    exact Set.toFinite _
  letI := hX
  let f := B.M.chart j
  let d := fun x i => (minpoly ℚ (f x i)).natDegree
  let I := {i : Fin B.n // ¬∃ v, ∀ x, f x i = v}
  obtain ⟨a,b,hab⟩ := exists_pair_ne B.X
  have he : f a ≠ f b := fun h' => hab (B.M.eq_of_chart_eq (hj a) (hj b) h')
  obtain ⟨l,hl⟩ := Function.ne_iff.mp he
  haveI : Nonempty I := ⟨⟨l,by rintro ⟨v,hv⟩;exact hl ((hv a).trans (hv b).symm)⟩⟩
  obtain ⟨D,hD⟩ := Finite.exists_le (d a)
  let L := Module.finrank ℚ Gaussian.field * (D+1)
  let M := |H| * (L:ℝ)^(B.n*k)
  have ht (i : I) : {x ∈ below (ellipticSum h).V (whole B.X) | polyHeight M (B.n*k) (f x i.val)}.Finite := by
    apply finite_scalar_below_complex hd h (coord_regular hj i.val)
    rintro ⟨v,hv⟩
    exact i.property ⟨v,fun x => hv x (mem_univ _)⟩
  apply (finite_iUnion ht).subset
  rintro x ⟨hx,hc⟩
  obtain ⟨i,hi⟩ := Finite.exists_max (fun i : I => d x i.val)
  have hi' : 1 ≤ d x i.val := minpoly.natDegree_pos (hc i.val).1.isIntegral
  have hu (z : Fin B.n) : d x z ≤ (D+1)*d x i.val := by
    by_cases he : ∃ v, ∀ x, f x z = v
    · obtain ⟨v,hv⟩ := he
      have hh : d x z = d a z := by unfold d;rw [hv x,hv a]
      rw [hh]
      exact (hD z).trans ((Nat.le_succ D).trans (le_mul_of_one_le_right' hi'))
    exact (hi ⟨z,he⟩).trans (le_mul_of_one_le_left' (Nat.succ_pos D))
  have hb : coordinateDegree (f x) ≤ (L*d x i.val)^B.n := by
    unfold L
    rw [mul_assoc]
    exact degree_le_pow ((Nat.zero_le _).trans_lt j.isLt) hc hu
  have h' : H*(coordinateDegree (f x):ℝ)^k ≤ M*(d x i.val:ℝ)^(B.n*k) := calc
    _ ≤ |H| * (((L*d x i.val)^B.n:ℕ):ℝ)^k :=
      mul_le_mul (le_abs_self H) (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hb) _) (by positivity) (abs_nonneg _)
    _ = _ := by unfold M;rw [Nat.cast_pow,Nat.cast_mul,←pow_mul,mul_pow,mul_assoc]
  exact mem_iUnion.mpr ⟨i,hx,(hc i.val).1,(hc i.val).2.mono h'⟩

/-- The point height and degree are measured in the original
projective embedding. The model and the curve need not be arithmetic. -/
theorem finite_projective_below_complex {Y : Subvariety B.X} (hd : sdim Y ≤ 1)
    {n : ℕ} {W : Fin n → Variation B.M 2} (h : ∀ i, (W i).IsElliptic)
    (H : ℝ) (k : ℕ) :
    {x ∈ below (ellipticSum h).V Y | ProjectiveHeightAtMost B x (H*(projectiveDegree B x:ℝ)^k)}.Finite := by
  let V := (ellipticSum h).V
  obtain ⟨x,hx,hx'⟩ := B.M.exists_goodCoordinates Y
  obtain ⟨i,hi⟩ := Segre.exists_nonzero (B.M.nonzero x)
  let G := B.M.goodCoordinates Y (Order.height Y).toNat ∩ {x | B.M.rep x i ≠ 0}
  have ho : IsOpen G := (B.M.isOpen_goodCoordinates _ _).inter (B.M.isOpen_chartDomain i)
  have he : (G ∩ (Y : Set B.X)).Nonempty := ⟨x,⟨hx,hi⟩,hx'⟩
  haveI := Subtype.irreducibleSpace (SmoothPiece.irreducible_open ho he)
  let A : ModelObj := ⟨_,B.n,B.M.onOpenClosed ho Y.isClosed,
    (B.M.smooth_on_goodCoordinates ho (fun _ h => h.1.1)).smooth⟩
  let P : SmoothPiece B Y := ⟨A,Subtype.val,(B.M.sameCoordinates_onOpenClosed ho Y.isClosed).regular,
    Topology.IsEmbedding.subtypeVal,G,ho,Subtype.range_val⟩
  have hr : P.regular.imageClosure (whole P.B.X) = Y := by
    apply SetLike.coe_injective
    change closure (P.val '' univ) = _
    rw [image_univ,P.closure_range]
  have hdim : sdim (whole P.B.X) = sdim Y := by
    rw [←P.regular.sdim_imageClosure_eq_of_injOn _ P.embedding.injective.injOn,hr]
  have hdef : (V.pullback P.regular).data.e (whole P.B.X) = V.data.e Y := by
    rw [Variation.source_defect_sdim,Variation.source_defect_sdim,
      (V.pullback_ranks P.regular B.smooth _).2,hr,hdim]
  have hc : ((Y : Set B.X) ∩ Gᶜ).Finite := by
    apply B.M.finite_proper_curve hd (Y.isClosed.inter ho.isClosed_compl) inter_subset_left
    exact fun h => (h hx').2 ⟨hx,hi⟩
  let U := fun i => (W i).pullback P.regular
  have hU : ∀ i, (U i).IsElliptic := h
  have hV : ellipticSum hU = WeightedVariation.pullback P.regular (ellipticSum h) := by
    unfold ellipticSum joint
    rw [WeightedVariation.pullback_sum,List.map_ofFn]
    rfl
  have hj (t : P.B.X) : P.B.M.rep t i ≠ 0 := t.property.1.2
  have hf := finite_height_chart (B:=P.B) (hdim.le.trans hd) hj hU H k
  rw [hV] at hf
  apply ((hf.image P.val).union hc).subset
  rintro y ⟨⟨hy,ht⟩,hh⟩
  by_cases hz : y ∈ G
  · obtain ⟨t,rfl⟩ := P.range_val.symm.subset ⟨hz,hy⟩
    rw [projectiveDegree_eq_chart _ hz.2] at hh
    refine Or.inl ⟨t,⟨⟨mem_univ _,?_⟩,hh.coordinates i⟩,rfl⟩
    change V.pointOrbitRank (P.val t) < (V.pullback P.regular).data.e (whole P.B.X)
    rwa [hdef]
  exact Or.inr ⟨hy,hz⟩

/-- On any smooth complex model of dimension at most one, the
numerically atypical locus of an elliptic sum contains only finitely
many points of projective Weil height polynomial in their degree. -/
theorem finite_elliptic_polynomial_height_complex
    (hd : sdim (whole B.X) ≤ 1) {n : ℕ} {W : Fin n → Variation B.M 2} (h : ∀ i, (W i).IsElliptic)
    (H : ℝ) (k : ℕ) :
    {x | x ∈ locus (ellipticSum h).V.data.numerical ∧
      ProjectiveHeightAtMost B x (H*(projectiveDegree B x:ℝ)^k)}.Finite := by
  let V := (ellipticSum h).V
  rw [V.locus_numerical_curve hd (B.smooth.2.analyticCover B.M.classicallyConnected)]
  apply (finite_projective_below_complex hd h H k).subset
  rintro x ⟨hx,hh⟩
  refine ⟨⟨mem_univ _,?_⟩,hh⟩
  change V.pointOrbitRank x + 2 ≤ V.data.a (whole B.X) at hx
  change V.pointOrbitRank x < V.data.a (whole B.X) - sdim (whole B.X)
  omega

end
end ZilberPink.ConjugateCount
