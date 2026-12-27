import ZilberPink.FamilyComparison.LoopInclusion
import ZilberPink.MatchingLieKernel
import ZilberPink.MatchingLieNonmeagre
import ZilberPink.ArithmeticFullMatches
import ZilberPink.RelativeLineBetti
import ZilberPink.MatchingOneConclusion
import ZilberPink.FilteredLie.Curves
import ZilberPink.PeriodModelComparison
import ZilberPink.AffinePowerPeriod
import ZilberPink.ABAProduct
import ZilberPink.BKUFiberBranchMoving
import ZilberPink.MatchingTensorFill
import ZilberPink.FamilyComparison.Residual

/-!
# Finite trace orbits from nonmeagre matching

An orbit match at a generic point of a joint variation makes the
projection to the target faithful on joint monodromy Lie. Finiteness
passes to the joint system through its adjoint and then to the first
summand. Neither summand needs full monodromy Lie.

For matches between different bases, work on a dominant correspondence
and then on a dense open admitting faithful spreads. Dominance over the
target is unnecessary.
-/

namespace ZilberPink.Coordinates

open Set Function HodgeSum
noncomputable section

variable {A B : ModelObj} {z : A.X} {r : ℕ}

theorem Variation.stableBetti_of_stable (V : Variation A.M r)
    (ha : A.M.StableOverAlgebraics) (x : A.X) : V.StableBetti (A := A) x := by
  refine ⟨A, ha, id, A.M.regular_id, r, V.piMatrices (A.M.point x), 1, ?_, ?_⟩
  · exact fun _ _ h => by simpa only [Matrix.one_mulVec] using h
  intro g
  rw [mul_one, one_mul]
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
  subst g
  rfl

namespace FaithfulSpread

variable (D : FaithfulSpread A z) {w : ℤ} (V : WeightedVariation A.M w)

theorem finite_of_generic_joint_match (W : WeightedVariation A.M w) {o : A.X}
    (hm : (V.plus W).V.dimPointLie o = (V.plus W).V.data.g (whole A.X))
    (he : (V.plus W).V.pointOrbitRank o = W.V.pointOrbitRank o)
    (hw : D.FiniteTraceOrbit W.V) : D.FiniteTraceOrbit V.V := by
  let J := (V.plus W).V
  let Q := projRight V.r W.r
  have h := V.weight.trans W.weight.symm
  have hQ : J.ChartQuotient W.V o o Q o :=
    ⟨J.covers o, W.V.covers o, V.V.directSum_compatible_right W.V h (J.covers o)⟩
  have hi := hQ.injOn_monodromy_lie A.smooth h hm he
  have hR : J.LoopMap W.V o Q.l := by
    intro γ
    rw [show (J.transportChange γ).l = _ from V.V.directSum_transport W.V h γ]
    exact Q.l_eq (project_right _ _)
  obtain ⟨E⟩ := D.exists_at o
  have hJ := E.finite_of_injOn_monodromy_lie hR hi ((D.finite_iff_at E W.V).mp hw)
  have hV := ((E.finite_iff_stableBetti J o).mp hJ).of_inclusion
    (V.V.directSum_loopInclusion_left (A := A) W.V h o)
  exact (D.finite_iff_stableBetti V.V o).mpr hV

variable (W : WeightedVariation B.M w)

/-- The matched target can itself be on a complex base. Only its
representation needs a stable Betti inclusion. -/
theorem finite_of_nonmeagre_betti_matches {y : B.X}
    (hw : W.V.StableBetti (A := B) y) (hn : ¬ IsMeagre (A.M.value ⁻¹' V.matchedPoints W)) :
    D.FiniteTraceOrbit V.V := by
  obtain ⟨C, f, g, hf, hg, hd, hm⟩ := (V.nonmeagre_matches_iff_correspondence W).mp hn
  obtain ⟨P, hP⟩ := C.exists_faithful_piece
  have he : DenseRange P.val := dense_iff_closure_eq.mpr P.closure_range
  let U := WeightedVariation.pullback (hf.comp P.regular) V
  let T := WeightedVariation.pullback (hg.comp P.regular) W
  obtain ⟨o, _, ho⟩ := ((U.plus T).V.group_isGreatest (whole P.B.X)).1
  obtain ⟨E⟩ := hP o
  have hT := (E.finite_iff_stableBetti T.V o).mpr (hw.pullback (hg.comp P.regular) o)
  have hU := E.finite_of_generic_joint_match U T ho (hm (P.val o)) hT
  exact (D.finite_iff_dominant_betti V.V (hf.comp P.regular) (hd.comp he hf.continuous) o).mpr
    ((E.finite_iff_stableBetti U.V o).mp hU)

theorem finite_of_nonmeagre_arithmetic_matches (hb : B.M.StableOverAlgebraics)
    (hn : ¬ IsMeagre (A.M.value ⁻¹' V.matchedPoints W)) : D.FiniteTraceOrbit V.V := by
  let y := Classical.arbitrary B.X
  exact D.finite_of_nonmeagre_betti_matches V W (W.V.stableBetti_of_stable hb y) hn

/-- In weight zero the full arithmetic target can vary with the point. -/
theorem finite_of_nonmeagre_full_matches (U : WeightedVariation A.M 0)
    (hn : ¬ IsMeagre (A.M.value ⁻¹' U.arithmeticFullMatches)) : D.FiniteTraceOrbit U.V := by
  obtain ⟨B, T, _, hb, _, ht⟩ := U.nonmeagre_arithmeticFullMatches_iff.mp hn
  exact D.finite_of_nonmeagre_arithmetic_matches U T hb ht

theorem finite_of_moving_matches {T : Variation A.M r} {x : A.X}
    (E : T.MonodromySplit A.smooth x)
    (hn : ¬ IsMeagre (A.M.value ⁻¹' E.moving.weighted.arithmeticFullMatches)) :
    D.FiniteTraceOrbit T := by
  obtain ⟨F⟩ := D.exists_at x
  exact (F.finite_iff_at D T).mp
    ((F.finite_moving_iff E).mp (F.finite_of_nonmeagre_full_matches E.moving.weighted hn))

end FaithfulSpread
end
end ZilberPink.Coordinates

/-!
## Large Hodge orbits on principal opens

Only a positive period dimension is needed in the reduction to a line.
The dimension of the ambient principal open can exceed the orbit dimension.
-/

namespace ZilberPink.Coordinates

open Set Function AffinePrincipal
noncomputable section

theorem ComplexLineMatches.large_principal (h : ComplexLineMatches) {d : ℕ}
    (p : PrimeChart.Pol d) (hp : p ≠ 0) :
    let A := obj p hp
    ∀ (V : WeightedVariation A.M 0) (z : A.X), V.V.FullMonodromyLie A.smooth z →
      (∀ x, V.V.monodromyDimension x = V.r) → 1 < V.V.data.a (whole A.X) →
      ¬ IsMeagre (A.M.value ⁻¹' V.arithmeticFullMatches) := by
  intro A V z hF hm ha hn
  have hr : 4 ≤ V.r := by
    by_contra! hr
    exact not_le_of_gt ha (V.V.domain_le_one_low_rank (by omega) _)
  have hpos : 0 < V.V.data.p (whole A.X) := by
    have hz : 0 ≤ V.V.data.p (whole A.X) := Int.natCast_nonneg _
    by_contra! h
    have hh := V.V.monodromyDimension_zero_of_period_zero (A := A) z (le_antisymm h hz)
    rw [hm] at hh
    omega
  cases d with
  | zero =>
    have hd := V.V.period_le_sdim (whole A.X)
    rw [show sdim (whole A.X) = 0 from dimension p hp] at hd
    exact not_le_of_gt hpos hd
  | succ d =>
    obtain ⟨U, hu, hne, hU⟩ := PathCover.exists_open_affineSlices hp
    let E := points p
    obtain ⟨x, hx, hmax, hbad⟩ := V.exists_bad_mark hn (E.isOpenMap U hu) (hne.image E)
    obtain ⟨y, hy, hy'⟩ := hx
    obtain ⟨L, hL⟩ := hU y hy
    let B := obj L.equation L.equation_ne
    let f : B.X → A.X := L.parametrization
    have hf : B.M.RegularInCharts A.M f := L.regular_parametrization
    have ht : x ∈ range f := by
      rw [← show into p y = x from congrArg A.M.value hy']
      exact L.full_range y hL
    obtain ⟨u, he⟩ := ht
    have hxm : V.V.pointOrbitRank (f u) = V.V.data.a (whole A.X) := he ▸ hmax
    have hl (b : B.X) : Surjective (FundamentalGroup.map hf.onPoints (B.M.point b)) :=
      L.loops_parametrization hp _
    let W := WeightedVariation.pullback hf V
    have hW : W.V.FullMonodromyLie B.smooth u :=
      V.V.full_pullback_of_loops_max hf hxm hl (hF.at_point _)
    have hm' (b : B.X) : W.V.monodromyDimension b = W.r := by
      change (V.V.pullback hf).monodromyDimension b = V.r
      rw [Variation.monodromyDimension, V.V.monodromy_lie_pullback_of_loops hf hl]
      exact hm (f b)
    have hp' : W.V.data.p (whole B.X) = 1 :=
      V.V.period_one_of_surjective_loops hf hl (dimension L.equation L.equation_ne) hpos
    have ha' : 1 < W.V.data.a (whole B.X) := ha.trans_eq (V.V.domain_pullback_of_max hf hxm).symm
    exact h.full L.equation L.equation_ne W u hW hr hm' hp' ha' (hbad B f hf ⟨u, he⟩)

end
end ZilberPink.Coordinates

/-!
## Transferring arithmetic matches through dominant auxiliary models

A full moving variation on a principal open can control the moving
adjoint upstairs through the marked sheet of a finite direct image.
-/

namespace ZilberPink.Coordinates

open Function Set WeightedVariation
noncomputable section

variable {A B C : ModelObj}

namespace WeightedVariation

/-- Both maps from the auxiliary model are dominant. The role of
the second map is only to reach an open set of matches. -/
theorem nonmeagre_arithmeticFullMatches_transfer (V : WeightedVariation A.M 0)
    (W : WeightedVariation B.M 0) {f : C.X → A.X} {g : C.X → B.X}
    (hf : C.M.RegularInCharts A.M f) (hg : C.M.RegularInCharts B.M g)
    (hd : DenseRange f) (he : DenseRange g)
    (hj : ∀ x, V.OrbitMatch (A := A) (B := B) W (f x) (g x))
    (hn : ¬ IsMeagre (B.M.value ⁻¹' W.arithmeticFullMatches)) :
    ¬ IsMeagre (A.M.value ⁻¹' V.arithmeticFullMatches) := by
  obtain ⟨D, T, u, hD, hT, hm⟩ := W.nonmeagre_arithmeticFullMatches_iff.mp hn
  obtain ⟨U, ho, hu, hU⟩ := (W.nonmeagre_matches_iff_open T).mp hm
  let R := pullback hf V
  have hR : ¬ IsMeagre (C.M.value ⁻¹' R.matchedPoints T) := by
    apply (R.nonmeagre_matches_iff_open T).mpr
    refine ⟨g ⁻¹' U, ho.preimage hg.continuous, he.exists_mem_open ho hu, fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := hU hx
    exact ⟨y, show V.OrbitMatch T (f x) y from (hj x).trans hy⟩
  obtain ⟨E, j, k, hj', hk, hjD, hE⟩ := (R.nonmeagre_matches_iff_correspondence T).mp hR
  refine V.nonmeagre_arithmeticFullMatches_iff.mpr ⟨D, T, u, hD, hT, ?_⟩
  exact (V.nonmeagre_matches_iff_correspondence T).mpr
    ⟨E, f ∘ j, k, hf.comp hj', hk, hd.comp hjD hf.continuous, hE⟩

end WeightedVariation

/-- Push a moving adjoint along the finite covering leg of the
correspondence. The resulting full system accounts for at least
the original generic orbit dimension. -/
theorem WeightedVariation.exists_comparison_of_dominant_cover
    (V : WeightedVariation A.M 0) {z : A.X} (hv : V.V.FullMonodromyLie A.smooth z)
    {f : C.X → A.X} {g : C.X → B.X}
    (hf : C.M.RegularInCharts A.M f) (hg : C.M.RegularInCharts B.M g)
    (hd : DenseRange f) (he : DenseRange g) (hc : IsCoveringMap hg.onPoints)
    (hs : ∀ y, (g ⁻¹' {y}).Finite) :
    ∃ (W : WeightedVariation B.M 0) (y : B.X), W.V.FullMonodromyLie B.smooth y ∧
      (∀ t, W.V.monodromyDimension t = W.r) ∧ V.V.data.a (whole A.X) ≤ W.V.data.a (whole B.X) ∧
      ∀ t, V.OrbitMatch W (f t) (g t) := by
  let R := pullback hf V
  let x := Classical.arbitrary C.X
  have hr : R.V.FullMonodromyLie C.smooth x :=
    (V.V.pullback_fullMonodromyLie_iff_of_dense hf hd x).mpr (hv.at_point _)
  obtain ⟨E⟩ := R.V.exists_monodromySplit_smooth C.smooth x
  obtain ⟨q, ⟨K⟩⟩ := hg.exists_directImageCharts hc (B.M.point (g x)) (hs _)
  let T := K.push E.moving.variation
  obtain ⟨D⟩ := T.exists_monodromySplit_smooth B.smooth (g x)
  let W := D.moving.weighted
  have hk := (K.quotient_push_moving (A := C) (B := B) E D).representation
  have hu : V.V.data.a (whole A.X) ≤ W.V.data.a (whole B.X) := by
    have h₁ := hk.orbit_le (whole C.X)
    rw [hr.moving_orbit E, (D.moving.variation.pullback_ranks hg B.smooth _).2,
      hg.imageClosure_whole he] at h₁
    change (V.V.pullback hf).data.a (whole C.X) ≤ W.V.data.a (whole B.X) at h₁
    rw [(V.V.pullback_ranks hf A.smooth _).2, hf.imageClosure_whole hd] at h₁
    exact h₁
  refine ⟨W, g x, D.fullLie, D.moving_rank_at, hu, ?_⟩
  intro t
  obtain ⟨φ, hφ⟩ := hk.preferred t
  have hm := E.moving.weighted.orbitMatch_of_representation (A := C) (B := B)
    W hφ.self.2.2.1 hφ.self.2.2.2
  have ht : R.V.pointOrbitRank t = E.moving.variation.pointOrbitRank t := by
    letI := C.M.t1
    rw [← R.V.domain_point, ← E.moving.variation.domain_point]
    exact congrFun (hr.moving_orbit E).symm _
  exact (R.orbitMatch_iff_of_representation W (U := E.moving.weighted)
    (R.V.endSubsystem_representation C.smooth x E.moving) ht (g t)).mpr hm

theorem ComplexLineMatches.large_full (h : ComplexLineMatches) (V : WeightedVariation A.M 0)
    {z : A.X} (hv : V.V.FullMonodromyLie A.smooth z) (ha : 1 < V.V.data.a (whole A.X)) :
    ¬ IsMeagre (A.M.value ⁻¹' V.arithmeticFullMatches) := by
  obtain ⟨d, ⟨F⟩⟩ := A.M.exists_coverProjection
  let C := F.sourceModel
  let B := F.targetModel
  let f := F.sourcePiece.val
  let g := F.project
  let hf : C.M.RegularInCharts A.M f := F.sourcePiece.regular
  let hg : C.M.RegularInCharts B.M g := F.project_regular
  have hd : DenseRange f := dense_iff_closure_eq.mpr F.sourcePiece.closure_range
  have he : DenseRange g := F.project_surjective.denseRange
  obtain ⟨W, y, hw, hr, hu, hm⟩ := V.exists_comparison_of_dominant_cover hv hf hg hd he
    F.project_cover F.project_finite
  exact V.nonmeagre_arithmeticFullMatches_transfer W hf hg hd he hm
    (h.large_principal F.p F.ne_zero W y hw hr (ha.trans_le hu))

end
end ZilberPink.Coordinates

/-!
## The one-point test and general Betti inclusion

The universal one-point test on punctured principal lines is equivalent
to nonmeagre arithmetic matching of every full weight-zero variation,
on arbitrary smooth models. For positive period dimension the external
square has orbit dimension at least two, even in the filling case.
For zero period dimension fullness forces the point orbit ranks to vanish.
-/

namespace ZilberPink.Coordinates

open Set Function WeightedVariation
noncomputable section

variable {A : ModelObj} (V : WeightedVariation A.M 0) {z : A.X}

theorem ComplexLineMatches.nonmeagre_full (h : ComplexLineMatches)
    (hv : V.V.FullMonodromyLie A.smooth z) : ¬ IsMeagre (A.M.value ⁻¹' V.arithmeticFullMatches) := by
  by_cases hp : V.V.data.p (whole A.X) = 0
  · have hm := V.V.monodromyDimension_zero_of_period_zero (A := A) z hp
    have ha : V.V.data.a (whole A.X) = 0 := by
      rw [← hv.orbitFromMonodromy.at_point z]
      apply Filtered.rank_eq_zero_of_le
      rw [show lieSpace (V.V.rational_algebraicMonodromy z) = ⊥ from Submodule.finrank_eq_zero.mp hm]
      exact bot_le
    have he : V.arithmeticFullMatches = univ := by
      apply eq_univ_of_forall
      intro x
      apply V.arithmetic_match_of_zero
      exact le_antisymm (((V.V.domain_isGreatest _).2 ⟨x, mem_univ x, rfl⟩).trans_eq ha)
        (Filtered.rank_nonneg _ _)
    letI := A.M.locallyCompactSpace_points
    rw [he, preimage_univ]
    exact not_isMeagre_of_isOpen isOpen_univ ⟨A.M.point z, mem_univ _⟩
  let B := A.product A
  let W : WeightedVariation B.M 0 := ⟨_, V.V.productSum V.V rfl, V.weight⟩
  let u : B.X := ⟨z, z⟩
  have hw : W.V.FullMonodromyLie B.smooth u := V.V.productSum_fullMonodromyLie V.V rfl hv hv u
  have ha : 1 < W.V.data.a (whole B.X) := by
    have hn : 0 ≤ V.V.data.p (whole A.X) := Int.natCast_nonneg _
    have he : W.V.data.p (whole B.X) = V.V.data.p (whole A.X) + V.V.data.p (whole A.X) :=
      V.V.productSum_period V.V rfl
    have hl := W.V.period_le_domain (whole B.X)
    omega
  let f : B.X → A.X := ProjectiveModel.Product.fst
  have hf : B.M.RegularInCharts A.M f := A.M.regular_fst A.M
  have hd : Surjective f := fun x => ⟨⟨x, x⟩, rfl⟩
  have hmatch (x : B.X) : V.OrbitMatch W (f x) x := by
    let T := V.V.pullback (A.M.regular_snd A.M)
    have ht : (W.V.pullback B.M.regular_id).LocalHodgeRepresentation (V.V.pullback hf) :=
      (T.directSum_quotient_right (V.V.pullback hf) rfl).representation
    exact V.orbitMatch_of_pullbacks W (C := B) ht x
  exact V.nonmeagre_arithmeticFullMatches_transfer W hf B.M.regular_id hd.denseRange
    surjective_id.denseRange hmatch (h.large_full W hw ha)

theorem oneArithmeticMatch_iff_all_full :
    OneArithmeticMatch ↔ ∀ (B : ModelObj) (U : WeightedVariation B.M 0) (x : B.X),
      U.V.FullMonodromyLie B.smooth x → ¬ IsMeagre (B.M.value ⁻¹' U.arithmeticFullMatches) := by
  constructor
  · exact fun h _ U _ hU => h.line.nonmeagre_full U hU
  intro h p hp _ B U x hU _ _ _ _
  by_contra hn
  have ht := h B U x hU
  rw [not_nonempty_iff_eq_empty.mp hn, preimage_empty] at ht
  exact ht IsMeagre.empty

theorem OneArithmeticMatch.primitiveBetti (h : OneArithmeticMatch) : PrimitiveBetti := by
  intro B r U x D
  obtain ⟨E⟩ := U.exists_monodromySplit_smooth B.smooth x
  exact (D.finite_iff_primitive U).mp
    (D.finite_of_moving_matches E (h.line.nonmeagre_full E.moving.weighted E.fullLie))

end
end ZilberPink.Coordinates

/-!
## Generic moving realization is equivalent to arithmetic matching

The dense open is allowed to depend on the variation. Arithmetic
stability is imposed on the auxiliary target, never on that open
or the finite covering used by the loop realization.
-/

namespace ZilberPink.Coordinates

open Set Function WeightedVariation
noncomputable section

variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X}

theorem Variation.MonodromySplit.genericRealization_iff_nonmeagre
    (E : V.MonodromySplit A.smooth z) :
    V.GenericMovingRealization (A := A) ↔
      ¬ IsMeagre (A.M.value ⁻¹' E.moving.weighted.arithmeticFullMatches) := by
  let U := E.moving.weighted
  constructor
  · rintro ⟨P, ⟨R⟩⟩
    have hd : DenseRange P.val := dense_iff_closure_eq.mpr P.closure_range
    have he (t : P.B.X) : (V.pullback P.regular).monodromySpace t = V.monodromySpace (P.val t) :=
      congrArg EndHodge.subspace (V.pullback_monodromy_lie_of_dense P.regular hd t)
    obtain ⟨G⟩ := V.exists_monodromySplit_smooth A.smooth (P.val (R.f R.z))
    obtain ⟨_, hG⟩ := (E.loopInclusion_change (A := A) G).loopMap
    have hh := (G.moving_pullback_subobjects R.D he).1.quotient.representation.trans
      ((E.representation_of_loopMap hG G.moving.weighted.weight).pullback P.regular)
    obtain ⟨F⟩ := R.W.V.exists_monodromySplit_smooth R.B.smooth (R.j R.z)
    let T := F.moving.weighted
    have hk : (T.V.pullback R.regular).LocalHodgeRepresentation (U.V.pullback (P.regular.comp R.map)) :=
      (R.moving_representation F).trans (hh.pullback R.map)
    refine U.nonmeagre_arithmeticFullMatches_iff.mpr ⟨R.B, T, R.j R.z, R.stable, F.fullLie, ?_⟩
    exact (U.nonmeagre_matches_iff_correspondence T).mpr
      ⟨R.C, P.val ∘ R.f, R.j, P.regular.comp R.map, R.regular, hd.comp R.onto.denseRange P.regular.continuous,
        U.orbitMatch_of_pullbacks T hk⟩
  intro hn
  obtain ⟨B, W, _, hb, _, hw⟩ := U.nonmeagre_arithmeticFullMatches_iff.mp hn
  obtain ⟨C, f, g, hf, hg, hd, hm⟩ := (U.nonmeagre_matches_iff_correspondence W).mp hw
  obtain ⟨o, D, L, hi⟩ := U.loopInclusion_of_matching_correspondence W hf hg hd hm
  obtain ⟨F⟩ := U.V.exists_monodromySplit_smooth A.smooth z
  have hj := (F.loopInclusion_change (A := A) D).trans (E.loopInclusion_bracket (A := A) F)
  exact V.genericRealization_of_dominant_inclusion hf hg hd hb L.moving.weighted E
    (hi.trans (hj.pullback hf o))

theorem WeightedVariation.genericRealization_iff_nonmeagre (U : WeightedVariation A.M 0)
    (hU : U.V.FullMonodromyLie A.smooth z) :
    U.V.GenericMovingRealization (A := A) ↔ ¬ IsMeagre (A.M.value ⁻¹' U.arithmeticFullMatches) := by
  constructor
  · rintro ⟨P, ⟨R⟩⟩
    have hd : DenseRange P.val := dense_iff_closure_eq.mpr P.closure_range
    let T := pullback P.regular U
    have ht := (U.V.pullback_fullMonodromyLie_iff_of_dense P.regular hd (R.f R.z)).mpr (hU.at_point _)
    obtain ⟨W, y, hW, hm⟩ := T.exists_full_target_of_loopRealization ht R
    have hn := T.nonmeagre_arithmeticFullMatches_iff.mpr
      ⟨R.B, W, y, R.stable, hW, T.nonmeagre_matches_of_forall W hm⟩
    exact U.nonmeagre_arithmeticFullMatches_transfer T P.regular P.B.M.regular_id hd
      surjective_id.denseRange (fun x => T.orbitMatch_self x) hn
  intro hn
  obtain ⟨B, W, _, hb, _, hm⟩ := U.nonmeagre_arithmeticFullMatches_iff.mp hn
  exact U.genericRealization_of_nonmeagre_matches W hb hm

theorem oneArithmeticMatch_iff_generic_realization :
    OneArithmeticMatch ↔ ∀ (B : ModelObj) (s : ℕ) (U : Variation B.M s),
      U.GenericMovingRealization (A := B) := by
  rw [oneArithmeticMatch_iff_all_full]
  constructor
  · intro h B _ U
    let x := Classical.arbitrary B.X
    obtain ⟨E⟩ := U.exists_monodromySplit_smooth B.smooth x
    exact E.genericRealization_iff_nonmeagre.mpr (h B E.moving.weighted x E.fullLie)
  intro h B U x hU
  exact (U.genericRealization_iff_nonmeagre hU).mp (h B _ U.V)

theorem FaithfulSpread.finite_of_generic_realization (D : FaithfulSpread A z)
    (h : V.GenericMovingRealization (A := A)) : D.FiniteTraceOrbit V := by
  obtain ⟨E⟩ := V.exists_monodromySplit_smooth A.smooth z
  exact D.finite_of_moving_matches E (E.genericRealization_iff_nonmeagre.mp h)

end
end ZilberPink.Coordinates
