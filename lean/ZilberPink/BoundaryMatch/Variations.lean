import ZilberPink.BoundaryMatch.Finiteness
import ZilberPink.BKUBranchPeriod
import ZilberPink.BKUFrozenFinite

/-!
# Period dimension one with an elliptic comparison of the moving part
-/

/-!
## Elliptic parameters in period dimension at most one

Fixing a moving parameter at a CM value removes an entire generic
isogeny class. Repeating such cuts bounds the dimensions of parameter
images by the period dimension, even on higher-dimensional bases.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp AffineLine ModelObj
noncomputable section

variable {S : ModelObj} {I : Type} [Finite I] {W : WeightedVariation S.M 1}
    {f : I → S.X → Space twice}

private theorem cm_drop {Y : Subvariety S.X} {u : I → ℂ} (h : Factors.Pattern f Y u)
    {x : S.X} (hx : x ∈ (Y : Set S.X)) {i : I}
    (hi : u i ∉ exceptional) (hc : values f x i ∈ exceptional) :
    (parameterClasses (values f x)).ncard < (parameterClasses u).ncard := by
  classical
  let v := values f x
  let F (i : I) := {j | PeriodMatch (u i) (u j)}
  let D := parameterClasses u \ {F i}
  choose a ha he using (show ∀ c : parameterClasses v, ∃ j, v j ∉ exceptional ∧
    {l | PeriodMatch (v j) (v l)} = c.val from fun c => c.property)
  have ht (c : parameterClasses v) : F (a c) ∈ D := by
    refine ⟨⟨a c, fun hj => ha c (show values f x (a c) ∈ exceptional from (h.fixed _ hj x hx).symm ▸ hj), rfl⟩, fun hh => ha c ?_⟩
    exact IsogenyHeight.exceptional_of_match hc (coord_notMem _) (h.related hx
      ((same_class_iff (periods u) i (a c)).mp hh.symm))
  let g : parameterClasses v → D := fun c => ⟨F (a c), ht c⟩
  have hg : Function.Injective g := by
    intro b c hh
    apply Subtype.ext
    rw [←he b, ←he c]
    exact (same_class_iff (periods v) _ _).mpr (h.related hx
      ((same_class_iff (periods u) _ _).mp (congrArg Subtype.val hh)))
  have hle : (parameterClasses v).ncard ≤ D.ncard := by
    simpa only [Nat.card_coe_set_eq] using Nat.card_le_card_of_injective g hg
  have hlt : D ⊂ parameterClasses u := lt_of_le_of_ne diff_subset
    (fun he => (he.ge (show F i ∈ parameterClasses u from ⟨i, hi, rfl⟩)).2 rfl)
  exact hle.trans_lt (ncard_lt_ncard hlt)

omit [Finite I] in
private theorem dominant_slot {k : ℕ} (hf : ∀ i, S.M.RegularInCharts line.M (f i))
    (e : Fin k → I) (hd : 0 < sdim ((select_regular hf e).imageClosure (whole S.X))) :
    ∃ i : I, (hf i).imageClosure (whole S.X) = whole line.X := by
  by_contra! hn
  let z := Classical.arbitrary S.X
  have hc (i : I) (x : S.X) : f i x = f i z := by
    let A := (hf i).imageClosure (whole S.X)
    have ha := sdim_strictMono line.smooth.1 (lt_of_le_of_ne (le_whole A) (hn i))
    have hz : ZilberPink.point (f i z) ≤ A := singleton_subset_iff.mpr (subset_closure ⟨z, mem_univ _, rfl⟩)
    rcases hz.eq_or_lt with he|hl
    · have hx : f i x ∈ (A : Set line.X) := subset_closure ⟨x, mem_univ _, rfl⟩
      rw [←he] at hx
      exact hx
    have hb := sdim_strictMono line.smooth.1 hl
    have h₁ : sdim (whole line.X) = 1 := sdim_whole twice
    have h₀ : sdim (ZilberPink.point (f i z)) = 0 := line.point_dim _
    omega
  have he (x : S.X) : select f e x = select f e z := by
    apply origin.power_ext line (Subsingleton.elim ..)
    intro i
    apply coord_injective
    exact (congrFun (select_values e x) i).trans
      ((congrArg coord (hc (e i) x)).trans (congrFun (select_values e z) i).symm)
  have ht : (select_regular hf e).imageClosure (whole S.X) ≤ ZilberPink.point (select f e z) :=
    closure_minimal (image_subset_iff.mpr (fun x _ => he x)) isClosed_singleton
  have hb := (sdim_strictMono (power k).smooth.1).monotone ht
  rw [(power k).point_dim] at hb
  exact hd.not_ge hb

/-- A CM fiber meeting the locus of generic relative dimension loses at
least one period dimension and at most one parameter image dimension. -/
private theorem cm_cut (P : Parameters W (values f)) (hf : ∀ i, S.M.RegularInCharts line.M (f i))
    {k : ℕ} (e : Fin k → I) (hd : 0 < sdim ((select_regular hf e).imageClosure (whole S.X))) :
    ∃ Z : Subvariety S.X, W.V.data.p Z < W.V.data.p (whole S.X) ∧
      sdim ((select_regular hf e).imageClosure (whole S.X)) ≤ sdim ((select_regular hf e).imageClosure Z) + 1 := by
  obtain ⟨i, hi⟩ := dominant_slot hf e hd
  obtain ⟨E, hE, hn, hb⟩ := (select_regular hf e).generic_relative_dim (whole S.X)
  let C := {t : Space twice | coord t ∈ exceptional}
  have hc : ¬ (whole S.X : Set S.X) ∩ f i ⁻¹' C ⊆ E := fun h =>
    hn ((hf i).subset_closed_of_dense_image (whole S.X) (H := C) (by rw [hi]; exact subset_univ _)
      (fun y _ => dense_CM_parameters y) hE h)
  obtain ⟨x, ⟨_, hx⟩, hx'⟩ := not_subset.mp hc
  letI := S.M.noetherian
  obtain ⟨Z, hZ, hxZ⟩ := exists_maximal_inside ((hf i).closed_fiberIn (whole S.X) (f i x))
    (Z := ZilberPink.point x) (singleton_subset_iff.mpr ⟨mem_univ _, rfl⟩)
  refine ⟨Z, W.V.period_lt_of_domain_lt S.smooth ?_, ?_⟩
  · obtain ⟨z, _, h, hr⟩ := P.domain_pattern hf (whole S.X)
    have hz : values f z i ∉ exceptional := by
      intro hu
      have ha : (hf i).imageClosure (whole S.X) ≤ ZilberPink.point (f i z) :=
        closure_minimal (image_subset_iff.mpr (fun t ht => coord_injective (h.fixed i hu t ht))) isClosed_singleton
      rw [hi] at ha
      have hh := (sdim_strictMono line.smooth.1).monotone ha
      have h₁ : sdim (whole line.X) = 1 := sdim_whole twice
      have h₀ : sdim (ZilberPink.point (f i z)) = 0 := line.point_dim _
      omega
    obtain ⟨t, ht, he⟩ := (W.V.domain_isGreatest Z).1
    have htx : f i t = f i x := (hZ.1 ht).2
    rw [hr, ←he, P.rank]
    exact Int.ofNat_lt.mpr (cm_drop h (mem_univ t) hz (by change coord (f i t) ∈ exceptional; rwa [htx]))
  have hlow := (hf i).fiber_dim hZ
  rw [hi, show sdim (whole line.X) = 1 from sdim_whole twice] at hlow
  have hu := hb Z (le_whole Z) (fun h => hx' (h (hxZ rfl)))
  omega

private def restrictParams (P : Parameters W (values f)) {A : ModelObj} {g : A.X → S.X}
    (hg : A.M.RegularInCharts S.M g) :
    Parameters (WeightedVariation.pullback hg W) (values (fun i => f i ∘ g)) :=
  ⟨fun x i => P.avoids (g x) i, fun x => P.factors (g x)⟩

omit [Finite I] in
private theorem select_comp {A : ModelObj} (g : A.X → S.X) {k : ℕ} (e : Fin k → I) :
    select (fun i => f i ∘ g) e = select f e ∘ g := by
  funext x
  apply origin.power_ext line (Subsingleton.elim ..)
  intro i
  apply coord_injective
  exact (congrFun (select_values e x) i).trans (congrFun (select_values e (g x)) i).symm

private theorem dimension_bound (n : ℕ) (P : Parameters W (values f))
    (hf : ∀ i, S.M.RegularInCharts line.M (f i)) {k : ℕ} (e : Fin k → I)
    (Y : Subvariety S.X) (hy : W.V.data.p Y ≤ n) :
    sdim ((select_regular hf e).imageClosure Y) ≤ n := by
  induction n using Nat.strong_induction_on generalizing S W f Y with
  | h n ih =>
    obtain ⟨B⟩ := S.exists_smoothPiece Y
    let U := WeightedVariation.pullback B.regular W
    let g := fun i => f i ∘ B.val
    have hg : ∀ i, B.B.M.RegularInCharts line.M (g i) := fun i => (hf i).comp B.regular
    have he : (select_regular hg e).imageClosure (whole B.B.X) = (select_regular hf e).imageClosure Y := by
      apply SetLike.coe_injective
      change closure (select (fun i => f i ∘ B.val) e '' univ) = _
      rw [image_univ, select_comp, B.closure_projection (select_regular hf e)]
    have hu : U.V.data.p (whole B.B.X) ≤ n := by
      rw [show U.V.data.p _ = _ from W.V.pullback_period B.regular S.smooth _, B.image_of_whole]
      exact hy
    rw [←he]
    by_contra! hn
    obtain ⟨Z, hp, hd⟩ := cm_cut (restrictParams P B.regular) hg e ((Int.natCast_nonneg n).trans_lt hn)
    change U.V.data.p Z < U.V.data.p (whole B.B.X) at hp
    have hz : 0 ≤ U.V.data.p Z := Int.natCast_nonneg _
    have ht := ih (U.V.data.p Z).toNat (by omega) (restrictParams P B.regular) hg Z
      (show U.V.data.p Z ≤ (U.V.data.p Z).toNat by omega)
    omega

/-- Every projection of regular elliptic parameters has image dimension
at most the period dimension on the same irreducible input. -/
theorem select_dimension_le_period (P : Parameters W (values f))
    (hf : ∀ i, S.M.RegularInCharts line.M (f i)) {k : ℕ} (e : Fin k → I) (Y : Subvariety S.X) :
    sdim ((select_regular hf e).imageClosure Y) ≤ W.V.data.p Y :=
  dimension_bound _ P hf e Y le_rfl

variable (P : Parameters W (values f)) (hf : ∀ i, S.M.RegularInCharts line.M (f i))
    (hp : W.V.data.p (whole S.X) ≤ 1)
    (htests : CurveTests hf (whole S.X))
include P hf hp htests

/-- Test the closures of projections of the entire base. The conclusion
applies to every closed input, with no properness assumption. -/
theorem finiteOptima_of_curve_tests : W.V.FiniteOptima := by
  by_cases h₀ : W.V.data.p (whole S.X) = 0
  · apply W.V.finiteOptima_of_orbitSpread
    intro x _ y _
    have he := W.V.pointOrbitRank_eq_of_chosen (z := x) le_rfl
      (W.V.chosenPeriodMap_eq_of_period_zero le_rfl S.smooth h₀ x y)
    omega
  have hn : 0 ≤ W.V.data.p (whole S.X) := Int.natCast_nonneg _
  have h₁ : W.V.data.p (whole S.X) = 1 := by omega
  let z := Classical.arbitrary S.X
  obtain ⟨A⟩ := S.M.exists_surjective_curve S.smooth
  apply (W.V.finiteOptima_iff_curve_one S.smooth h₁ le_rfl (W.V.monodromy_domainLevel S.smooth z) A).mpr
  have hA : sdim (whole A.C.X) ≤ 1 := by simp only [sdim, ←A.proj.smooth.eq_height, Nat.cast_one, le_refl]
  let g := fun i => f i ∘ A.f
  have hg : ∀ i, A.C.M.RegularInCharts line.M (g i) := fun i => (hf i).comp A.regular
  have he {k : ℕ} (e : Fin k → I) (hd : sdim ((select_regular hg e).imageClosure (whole A.C.X)) = 1) :
      (select_regular hg e).imageClosure (whole A.C.X) = (select_regular hf e).imageClosure (whole S.X) := by
    have hle : (select_regular hg e).imageClosure (whole A.C.X) ≤
        (select_regular hf e).imageClosure (whole S.X) := by
      apply closure_mono
      rintro _ ⟨t, _, rfl⟩
      exact ⟨A.f t, mem_univ _, (congrFun (select_comp A.f e) t).symm⟩
    rcases hle.eq_or_lt with hh|hh
    · exact hh
    have hl := sdim_strictMono (power k).smooth.1 hh
    have hu := (select_dimension_le_period P hf e (whole S.X)).trans hp
    omega
  have hu : inside (whole A.C.X : Set A.C.X) = univ := eq_univ_of_forall (fun _ => subset_univ _)
  rw [←hu]
  apply finite_curve_of_criteria (restrictParams P A.regular) hg hA
  constructor
  · intro e C hd
    have hh : C = _ := he e hd
    rw [hh] at hd ⊢
    exact htests.triples e hd
  · intro e C hd
    have hh : C = _ := he e hd
    rw [hh] at hd ⊢
    exact htests.pairs e hd

/-- At any domain level with proper period map the maximal atypical
members are finite and cover a proper algebraic subset of the base.
The definition of atypicality includes singular period values. -/
theorem bku_of_curve_tests {z : S.X} {Γ : Subgroup (RationalChange W.r)}
    (hg : W.V.monodromyGroup z ≤ Γ) (hl : W.V.DomainLevel S.smooth z Γ)
    (hproper : IsProperMap (W.V.hodgePeriodMap hg S.smooth)) :
    FiniteLocus (BKU.atypical W.V hg) ∧ ZilberPink.locus (BKU.atypical W.V hg) ≠ univ := by
  rw [BKU.atypical_eq W.V hg S.smooth hl hproper, W.V.atypicalBySheaf_eq,
    W.V.atypicalByDimension_eq S.smooth hg hl]
  exact (W.V.domainConclusion_of_finiteOptima S.smooth hg (W.V.domainGeometry S.smooth hg hl)
    (finiteOptima_of_curve_tests P hf hp htests)).2

end
end ZilberPink.Legendre.ModularValuation

/-!
## Projection tests with arbitrary fixed factors

Adding constant parameters cannot create new independent moving
projections. The comparison with a frozen fiber then removes the
need to present the fixed Hodge structures by Legendre parameters.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp AffineLine ModelObj
noncomputable section
variable {S : ModelObj} {I : Type} {f : I → S.X → Space twice} {D : Subvariety S.X}

variable (hf : ∀ i, S.M.RegularInCharts line.M (f i))

private theorem moving_projection {k : ℕ} (u : S.X) (e : Fin k → I ⊕ I)
    (hm : AllMoving ((select_regular (freezeSlots_regular hf u) e).imageClosure D)) :
    ∃ e' : Fin k → I, (select_regular (freezeSlots_regular hf u) e).imageClosure D =
      (select_regular hf e').imageClosure D := by
  have hs (i : Fin k) : ∃ j, e i = Sum.inr j := by
    cases h : e i with
    | inr j => exact ⟨j, rfl⟩
    | inl j =>
      exfalso
      apply hm i
      let v := jInvariant (coord (f j u))
      refine ⟨v, ?_⟩
      apply closure_minimal _ (closed_js (origin.slot_regular line k) (i := i) v)
      rintro _ ⟨x, _, rfl⟩
      refine (congrArg jInvariant (congrFun (select_values e x) i)).trans ?_
      rw [Function.comp_apply, h]
      rfl
  choose e' he using hs
  have ht : freezeSlots f u ∘ e = f ∘ e' := by
    funext i
    rw [Function.comp_apply, he]
    rfl
  refine ⟨e', SetLike.coe_injective ?_⟩
  change closure (select (freezeSlots f u) e '' _) = closure (select f e' '' _)
  unfold select
  rw [ht]

theorem CurveTests.freeze (h : CurveTests hf D) (u : S.X) :
    CurveTests (freezeSlots_regular hf u) D := by
  constructor
  · intro e C hd hr hm ha
    obtain ⟨e', he⟩ := moving_projection hf u e hm
    change C = _ at he
    rw [he] at hd hr hm ha ⊢
    exact h.triples e' hd hr hm ha
  intro e C hd hr hm ha
  obtain ⟨e', he⟩ := moving_projection hf u e hm
  change C = _ at he
  rw [he] at hd hr hm ha ⊢
  exact h.pairs e' hd hr hm ha

variable [Finite I] {W : WeightedVariation S.M 1}

theorem CurveTests.frozenFinite (h : CurveTests hf (whole S.X)) (P : Parameters W (values f))
    (hp : W.V.data.p (whole S.X) ≤ 1) (u : S.X) : (W.V.frozenPair u).FiniteOptima := by
  have hd : (W.V.frozenPair u).data.p (whole S.X) ≤ 1 := by
    rwa [ShortPower.period_frozenPair W u]
  have ht := CurveTests.freeze hf h u
  change (FrozenOne.pair W u).V.data.p (whole S.X) ≤ 1 at hd
  change (FrozenOne.pair W u).V.FiniteOptima
  exact finiteOptima_of_curve_tests (W := FrozenOne.pair W u) (P.frozenPair u) (freezeSlots_regular hf u) hd ht

/-- The second summand has period dimension zero. Its Hodge orbit
dimension and its interaction with the moving system are unrestricted. -/
theorem CurveTests.with_fixed (h : CurveTests hf (whole S.X)) (P : Parameters W (values f))
    (hp : W.V.data.p (whole S.X) ≤ 1) (C : WeightedVariation S.M 1)
    (hc : C.V.data.p (whole S.X) = 0) : (W.plus C).V.FiniteOptima :=
  FrozenOne.finiteOptima W C hc (CurveTests.frozenFinite hf h P hp)

/-- A local Hodge representation of the moving adjoint suffices.
The target variation can have arbitrary rank and pure weight. -/
theorem CurveTests.of_moving (h : CurveTests hf (whole S.X)) (P : Parameters W (values f))
    (hp : W.V.data.p (whole S.X) ≤ 1) {r : ℕ} {V : Variation S.M r}
    {z : S.X} (D' : V.MonodromySplit S.smooth z)
    (hr : W.V.LocalHodgeRepresentation D'.moving.variation) : V.FiniteOptima := by
  apply FrozenOne.moving_finiteOptima (B := S) V.asWeighted D'
  intro x
  let U := D'.moving.weighted
  have hrep : (FrozenOne.pair W x).V.LocalHodgeRepresentation (FrozenOne.pair U x).V :=
    WeightedVariation.representation_plus (WeightedVariation.representation_freeze (U := W) (U':=U) hr x) hr
  exact hrep.finiteOptima S.smooth (CurveTests.frozenFinite hf h P hp x)

open DomainQuotient in
/-- At a domain level with proper period map this includes the singularity
condition on the whole period image of a special subvariety. -/
theorem CurveTests.bku (h : CurveTests hf (whole S.X)) (P : Parameters W (values f))
    (hp : W.V.data.p (whole S.X) ≤ 1) {r : ℕ} {V : Variation S.M r}
    {z : S.X} (D' : V.MonodromySplit S.smooth z)
    (hr : W.V.LocalHodgeRepresentation D'.moving.variation)
    {a : S.X} {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup a ≤ Γ)
    (hl : V.DomainLevel S.smooth a Γ) (hproper : IsProperMap (V.hodgePeriodMap hg S.smooth)) :
    FiniteLocus (BKU.atypical V hg) ∧ ZilberPink.locus (BKU.atypical V hg) ≠ univ := by
  rw [BKU.atypical_eq V hg S.smooth hl hproper, V.atypicalBySheaf_eq,
    V.atypicalByDimension_eq S.smooth hg hl]
  exact (V.domainConclusion_of_finiteOptima S.smooth hg (V.domainGeometry S.smooth hg hl)
    (CurveTests.of_moving hf h P hp D' hr)).2

end
end ZilberPink.Legendre.ModularValuation
