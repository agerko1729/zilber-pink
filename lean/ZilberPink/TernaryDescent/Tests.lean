import ZilberPink.BKUReturnPointTransfer
import ZilberPink.TernaryDescent.Fields

/-!
# Finiteness criteria over arithmetic and complex bases

The arithmetic test ranges over every algebraic frozen fiber. It is
equivalent to finiteness at all domain levels with a proper map. The
complex test characterizes the connected neat sheaf formulation.
Neither universal estimate is proved here.
-/

namespace ZilberPink.Coordinates.RankOneProducts

open Set AffinePrincipal SpinProduct
noncomputable section

/-- Non-density of algebraic points whose orbit loss exceeds the
base dimension. The closed exceptional set can depend on the
variation and the chosen algebraic point. -/
def FrozenTernaryAt {d : ℕ} (p : PrimeChart.Pol d) (hp : p ≠ 0) : Prop :=
  ∀ (r : ℕ) (V : Variation (obj p hp).M r), V.weight = 0 → FullTernary (A := obj p hp) V →
    ∀ c : (obj p hp).X, (obj p hp).M.AlgebraicPoint c →
      (V.frozenPair c).BoundsArithmeticPoints (whole (obj p hp).X)

def FrozenTernaryTest : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), PrimeChart.ArithmeticProjection.Algebraic p →
    FrozenTernaryAt p hp

/-- Transfer the test in just the dimension of the given projection. -/
theorem arithmeticPoints_of_frozen {A : ModelObj} {d r : ℕ} {V : Variation A.M r}
    {z : A.X} {D : V.MonodromySplit A.smooth z} (ha : A.M.StableOverAlgebraics)
    (hD : Fuchsian.SpinSquare.Dimension.TernaryIdeals (A := A) D) (F : A.M.CoverProjection d)
    (hF : F.Arithmetic ha) (h : FrozenTernaryAt F.p F.ne_zero) :
    V.BoundsArithmeticPoints (whole A.X) := by
  let hB := stable F.p hF.1 F.ne_zero
  let L := {x : F.sourceModel.X | F.sourceModel.M.AlgebraicPoint x}
  obtain ⟨s, W, y, E, C, hE, hC, hL⟩ := F.ternary_frozen_family hD L
  let U := E.moving.variation
  let T := fun c : C => (U.frozenPair c.val).pullback F.project_regular
  let R := whole F.sourceModel.X
  have ht (c : C) : (T c).BoundsArithmeticPoints R := by
    obtain ⟨u, hu, he⟩ := hC c.property
    have hc : F.targetModel.M.AlgebraicPoint c.val := by
      apply hB.algebraicPoint_of_finite_orbit
      apply (finite_singleton c.val).subset
      rintro _ ⟨σ, rfl⟩
      change hB.act σ c.val = c.val
      rw [←he, ←hF.project_act hB, hF.source_stable.act_of_algebraicPoint σ hu]
    apply Variation.BoundsArithmeticPoints.pullback F.project_regular hF.source_stable hB (hF.project_act hB)
    rw [F.project_regular.imageClosure_whole F.project_surjective.denseRange]
    exact h _ U rfl (full_moving hE) c.val hc
  apply (RationalSweep.zero_iff V _).mp
  apply RationalSweep.of_piece F.sourcePiece V hF.source_stable ha hF.source_act
  apply (RationalSweep.zero_iff _ R).mpr
  choose M hM hn hm using ht
  obtain ⟨hclosed, hproper⟩ := Legendre.TriangleCusp.bounds_union (fun c => ⟨hM c, hn c⟩)
  refine ⟨_, hclosed, hproper, fun x hx ha' hl => ?_⟩
  letI := F.sourceModel.M.t1
  obtain ⟨c, hc, hinc⟩ := hL x ((hF.source_stable.singleton_iff_algebraicPoint x).mp ha')
  let i : C := ⟨c, hc⟩
  apply mem_iUnion_of_mem i
  apply hm i x hx ha'
  have hh := hinc (ZilberPink.point x) R (mem_singleton _) (le_whole _)
  let W' := V.pullback F.sourcePiece.regular
  change W'.data.a R - W'.data.a (ZilberPink.point x) ≤
    (T i).data.a R - (T i).data.a (ZilberPink.point x) at hh
  change W'.pointOrbitRank x < W'.data.e R at hl
  rw [Variation.domain_point, Variation.domain_point] at hh
  rw [Variation.source_defect_sdim] at hl ⊢
  exact lt_sub_iff_add_lt.mpr <| by
    have hdim : sdim R < W'.data.a R - W'.pointOrbitRank x :=
      lt_sub_iff_add_lt'.mpr (lt_sub_iff_add_lt.mp hl)
    exact lt_sub_iff_add_lt'.mp (hdim.trans_le hh)

theorem FrozenTernaryTest.pointTest (h : FrozenTernaryTest) : ternaryFamily.PointTest := by
  intro A ha W hw
  obtain ⟨z, D, hD⟩ := hw
  obtain ⟨d, F, hF⟩ := ha.exists_coverProjection
  exact arithmeticPoints_of_frozen ha hD F hF (h d F.p F.ne_zero hF.1)

end
end ZilberPink.Coordinates.RankOneProducts

/-! Non-density on the frozen tests is equivalent to finiteness
of optima on every stable ternary system, including nonarithmetic
closed inputs and arbitrary fixed factors. -/

namespace ZilberPink.Coordinates.RankOneProducts
open Set SpinProduct AffinePrincipal
noncomputable section

variable {A : ModelObj} {r : ℕ} {V : Variation A.M r}

theorem FrozenTernaryTest.finiteOptima (h : FrozenTernaryTest) (ha : A.M.StableOverAlgebraics)
    (hv : HasTernaryIdeals (B := A) V) : V.FiniteOptima := by
  obtain ⟨x, D, hD⟩ := hv
  apply FrozenOne.moving_square (B := A) V.asWeighted D
  let B := A.product A
  let U := D.moving.variation
  let W : WeightedVariation B.M 0 := ⟨_, U.productSum U rfl, rfl⟩
  have hb := A.M.stableOverAlgebraics_segre A.M ha ha
  have hm := full_moving hD
  have hs : FullTernary (A := B) W.V := hm.external hm rfl
  apply ((hs.arithmetic hb).finiteOptima_iff_arithmetic_drops hb).mpr
  apply (CMSweep.arithmeticCompetitors_iff (S := B) hb W.V).mp
  obtain ⟨y, E, hE, _⟩ := hs
  exact h.pointTest.competitors (B := B) (hb := hb) (W := W) ⟨y, E, hE⟩

theorem frozenTernaryTest_iff_finiteOptima :
    FrozenTernaryTest ↔ ∀ (A : ModelObj), A.M.StableOverAlgebraics →
      ∀ (r : ℕ) (V : Variation A.M r), HasTernaryIdeals (B := A) V → V.FiniteOptima := by
  refine ⟨fun h _ ha _ _ hv => h.finiteOptima ha hv, ?_⟩
  intro h d p hp ha r V _ hv c _
  let A := obj p hp
  obtain ⟨z, D, hD, _⟩ := hv
  have ht : HasTernaryIdeals (B := A) V := ⟨z, D, hD⟩
  have hc : HasTernaryIdeals (B := A) (V.frozenPair c) :=
    (ht.external ht rfl).pullback (B := A) (A.M.regular_id.segreMk (A.M.regular_const A.M c))
  have hf := h A (stable p ha hp) _ _ hc
  exact (Variation.boundsDrops_of_finite (hf _ (whole A.X).isClosed)).arithmeticPoints

/-- Proper period maps at an arbitrary domain level. The conclusion
includes the singular period-image test. -/
theorem FrozenTernaryTest.atypical (h : FrozenTernaryTest) (ha : A.M.StableOverAlgebraics)
    (hv : HasTernaryIdeals (B := A) V) {z : A.X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel A.smooth z Γ)
    (hp : IsProperMap (V.hodgePeriodMap hg A.smooth)) :
    FiniteLocus (BKU.atypical V hg) ∧ ZilberPink.locus (BKU.atypical V hg) ≠ univ := by
  rw [BKU.atypical_eq V hg A.smooth hl hp, V.atypicalBySheaf_eq, V.atypicalByDimension_eq A.smooth hg hl]
  exact (V.domainConclusion_of_finiteOptima A.smooth hg (V.domainGeometry A.smooth hg hl)
    (h.finiteOptima ha hv)).2

end
end ZilberPink.Coordinates.RankOneProducts

/-! Closed embeddings at integral domain levels test the stable
ternary conjecture. No neatness assumption is made here. -/

namespace ZilberPink.Coordinates.SpinProduct
open Set Matrix HodgeProduct Fuchsian.SpinSquare.Dimension
open private matrix_conjugate from ZilberPink.SpinDimensionConjugate
noncomputable section

variable {A : ModelObj} {r s : ℕ} {V : Variation A.M r} {W : Variation A.M s} {x : A.X}

/-- An injective map on loop matrices which identifies all returns
identifies the monodromy Lie algebras in rational coordinates. -/
theorem HasTernaryIdeals.of_loopMap (hv : HasTernaryIdeals (B := A) V)
    {F : Mat r →ₗ[ℂ] Mat s} (hm : V.LoopMap W x F) (hi : Function.Injective F) :
    HasTernaryIdeals (B := A) W := by
  obtain ⟨_, B, hB⟩ := hv
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth A.smooth x
  obtain ⟨E⟩ := W.exists_monodromySplit_smooth A.smooth x
  have he : (D.movingLie ℂ).toSubmodule.map F = (E.movingLie ℂ).toSubmodule := by
    rw [D.movingLie_complex, E.movingLie_complex]
    exact hm.map_lie
  have hs (X : D.movingLie ℂ) : X.val ∈ V.loopSpan x :=
    V.lie_le_loopSpan x (D.movingLie_complex.le X.property)
  let f : D.movingLie ℂ →ₗ⁅ℂ⁆ E.movingLie ℂ := {
    toLinearMap := (F.comp (D.movingLie ℂ).toSubmodule.subtype).codRestrict
      (E.movingLie ℂ).toSubmodule (fun u => he.le (Submodule.mem_map_of_mem u.property))
    map_lie' := by
      intro X Y
      apply Subtype.ext
      change F (X.val * Y.val - Y.val * X.val) = F X.val * F Y.val - F Y.val * F X.val
      rw [map_sub, hm.mul_span (hs X) (hs Y), hm.mul_span (hs Y) (hs X)] }
  have hf : Function.Bijective f := by
    refine ⟨fun X Y h => Subtype.ext (hi (congrArg Subtype.val h)), fun X => ?_⟩
    obtain ⟨Y, hY, h⟩ := he.ge X.property
    exact ⟨⟨Y, hY⟩, Subtype.ext h⟩
  let g := LieEquiv.ofBijective f hf
  have hg (v : Vec D.s) : E.E.asMatrix ℂ (coordMap g v) = F (D.E.asMatrix ℂ v) :=
    congrArg Subtype.val (coordMap_eq g v)
  refine ⟨x, E, (hB.change_mark D).of_equiv g fun σ v => (E.E.left_asMatrix ℂ).injective ?_⟩
  rw [hg, matrix_conjugate, matrix_conjugate, hg]
  exact (hm.rational σ (hs (D.movingLieEquiv ℂ v))).2

private def double (r : ℕ) : Mat r →ₗ[ℂ] Mat (r*2) where
  toFun X := box X 1
  map_add' X Y := by
    ext i j
    obtain ⟨a, b, rfl⟩ := exists_index i
    obtain ⟨c, d, rfl⟩ := exists_index j
    simp only [box_index, Matrix.add_apply, add_mul]
  map_smul' t X := by
    simpa only [one_smul, mul_one] using (box_smul X (1 : Mat 2) t 1)

open private SmallMaps.ternary small_single rank_two from ZilberPink.FilteredLie.Gluing

private theorem rankTwo (V : Variation A.M 2) : HasTernaryIdeals (B := A) V := by
  let x := Classical.arbitrary A.X
  obtain ⟨E⟩ := V.exists_monodromySplit_smooth A.smooth x
  exact ⟨x, E, SmallMaps.ternary (small_single (rank_two le_rfl)) E⟩

theorem HasTernaryIdeals.weightOneLift (hv : HasTernaryIdeals (B := A) V) (hw : V.weight = 0) :
    HasTernaryIdeals (B := A) (V.weightOneLift hw).V := by
  let U := Variation.constantElliptic A.M
  let T : WeightedVariation A.M 1 := ⟨_, V.tensorProduct U, by rw [Variation.tensorProduct_weight, hw, zero_add]; rfl⟩
  have hU : HasTernaryIdeals (B := A) U := rankTwo U
  have ht : HasTernaryIdeals (B := A) T.V := by
    apply hv.of_loopMap (F := double r) (x := Classical.arbitrary A.X)
    · intro γ
      symm
      apply V.transport_rep T.V (fun X => box X (1 : Mat 2)) box_one (fun X Y => by rw [box_mul, one_mul]) _ γ
      intro i j z hi hj hu hv
      change (box (V.change i j z) (1 : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.castRingHom ℂ) = _
      rw [box_map, Matrix.map_one _ (map_zero _) (map_one _)]
      rfl
    intro X Y h
    ext i j
    have he := congrArg (fun M : Mat (r*2) => M (Segre.index i (0 : Fin 2)) (Segre.index j (0 : Fin 2))) h
    simpa [double] using he
  exact HasTernaryIdeals.plus (U := T) (T := ⟨2, U, rfl⟩) ht hU

end
end ZilberPink.Coordinates.SpinProduct

namespace ZilberPink.Coordinates.RankOneProducts
open Set SpinProduct AffinePrincipal AffinePrincipal.Markers WeightedVariation
noncomputable section

variable {d : ℕ} {p : PrimeChart.Pol d} {A : ModelObj} {w : ℤ}

private theorem markers_algebraic (ha : PrimeChart.ArithmeticProjection.Algebraic p) :
    PrimeChart.ArithmeticProjection.Algebraic (cut p) := by
  classical
  let f := MvPolynomial.map (σ := Fin d) (algebraMap (algebraicClosure ℚ ℂ) ℂ)
  have hm (i : Index d) : marker p i ∈ f.range := by
    cases i with
    | none =>
      by_cases h : p = 1
      · rw [marker, if_pos h]
        exact ⟨2, map_ofNat f 2⟩
      rw [marker, if_neg h]
      exact Chow.exists_algebraic_lift ha
    | some a =>
      refine ⟨MvPolynomial.X a.1 + MvPolynomial.C (a.2.val : algebraicClosure ℚ ℂ), ?_⟩
      simp [f, marker]
  have ht : cut p ∈ f.range := f.range.prod_mem fun i _ =>
    f.range.mul_mem (hm i) (f.range.sub_mem (hm i) f.range.one_mem)
  obtain ⟨q, hq⟩ := ht
  rw [← hq]
  exact Chow.algebraic_map q

private theorem sum_ternary (L : List (WeightedVariation A.M w))
    (h : ∀ U ∈ L, HasTernaryIdeals (B := A) U.V) : HasTernaryIdeals (B := A) (sum L).V := by
  induction L with
  | nil => exact HasTernaryIdeals.of_period_zero rfl
  | cons U L ih => exact (h U (by simp)).plus (ih (fun W hW => h W (by simp [hW])))

/-- The proper-map conclusion for all ternary systems and all
domain levels containing monodromy on the specified base. -/
def TernaryProperAt (A : ModelObj) : Prop :=
  ∀ (r : ℕ) (V : Variation A.M r),
    HasTernaryIdeals (B := A) V → ∀ (z : A.X) (Γ : Subgroup (RationalChange r))
      (hg : V.monodromyGroup z ≤ Γ), V.DomainLevel A.smooth z Γ →
        IsProperMap (V.hodgePeriodMap hg A.smooth) →
          FiniteLocus (BKU.atypical V hg) ∧ ZilberPink.locus (BKU.atypical V hg) ≠ univ

def StableTernaryProper : Prop :=
  ∀ (A : ModelObj), A.M.StableOverAlgebraics → TernaryProperAt A

private theorem TernaryProperAt.weightOne {hp : p ≠ 0} (h : TernaryProperAt (base p hp))
    (W : WeightedVariation (obj p hp).M 1)
    (hw : HasTernaryIdeals (B := obj p hp) W.V) : W.V.OpenPointBound := by
  let B := base p hp
  let K := pullback (regular p hp) W
  let U := (enlarged p hp K).V
  have hU : HasTernaryIdeals (B := B) U := by
    apply sum_ternary (A := B)
    intro T hT
    rcases List.mem_cons.mp hT with rfl | hT
    · exact hw.pullback (B := B) (regular p hp)
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hT
    exact rankTwo _
  let z := Classical.arbitrary B.X
  let Γ := U.monodromyGroup z ⊔ U.integralDomainGroup B.smooth z
  have hg : U.monodromyGroup z ≤ Γ := le_sup_left
  obtain ⟨hl, F, hF⟩ := exists_identity_factor p hp K z
  have he : U.hodgePeriodMap hg B.smooth = F.embed := by
    funext x
    have ht := F.eq_map (B.M.value x)
    rw [hF] at ht
    exact ht.symm
  have ht := he.symm ▸ F.closed.isProperMap
  have hh := (h _ U hU z Γ hg hl.domain ht).1.1
  have hc := (finiteUnion_iff_maximal B.smooth.1).mpr hh
  rw [BKU.atypical_eq U hg B.smooth hl.domain ht, U.atypicalBySheaf_eq,
    U.atypicalByDimension_eq B.smooth hg hl.domain] at hc
  have hn := U.nondense_of_combined hg hl.domain hc
  have hb := (U.openOrbitBound_of_numerical_nondense B.smooth hn).points
  apply openPointBound_of_markers
  exact openPointBound_of_sum (W := K) (L := family p hp K) List.mem_cons_self hb

/-- In the converse one needs proper maps only in the tested dimension. -/
theorem frozen_of_proper (hp : p ≠ 0) (ha : PrimeChart.ArithmeticProjection.Algebraic p)
    (h : ∀ (A : ModelObj), A.M.StableOverAlgebraics → sdim (whole A.X) = d → TernaryProperAt A) :
    FrozenTernaryAt p hp := by
  have hB := h (base p hp) (stable _ (markers_algebraic ha) _) (dimension _ _)
  intro r V hw hv c _
  let A := obj p hp
  letI := A.M.t1
  obtain ⟨z, D, hD, _⟩ := hv
  have hV : HasTernaryIdeals (B := A) V := ⟨z, D, hD⟩
  let U := V.frozenPair c
  have hU : HasTernaryIdeals (B := A) U :=
    (hV.external hV rfl).pullback (B := A) (A.M.regular_id.segreMk (A.M.regular_const A.M c))
  have hu : U.weight = 0 := hw
  obtain ⟨O, hO, ⟨y, hy⟩, hpoint⟩ := hB.weightOne (U.weightOneLift hu) (hU.weightOneLift hu)
  refine ⟨Oᶜ, hO.isClosed_compl, fun ht => ht (mem_univ y) hy, fun x _ _ hl hx => ?_⟩
  have hi := U.weightOneLift_increment hu A.smooth (le_whole (ZilberPink.point x))
  rw [Variation.domain_point, Variation.domain_point] at hi
  have hm := hi.trans (hpoint x hx)
  change U.pointOrbitRank x < U.data.e (whole A.X) at hl
  rw [Variation.source_defect_sdim] at hl
  exact (not_lt.mpr hm) (lt_sub_iff_add_lt'.mpr (lt_sub_iff_add_lt.mp hl))

theorem frozenTernaryTest_iff_proper : FrozenTernaryTest ↔ StableTernaryProper :=
  ⟨fun h _ ha _ _ hv _ _ hg hl hp => h.atypical ha hv hg hl hp,
    fun h _ _ hp ha => frozen_of_proper hp ha (fun A hA _ => h A hA)⟩

end
end ZilberPink.Coordinates.RankOneProducts

/-! Closed period embeddings at connected neat levels give the
converse when arbitrary complex bases are allowed. -/

namespace ZilberPink.Coordinates.BKU
open Set SpinProduct WeightedVariation DomainQuotient
open RankOneProducts (sum_ternary)
noncomputable section

/-- The proper-map conjecture restricted to individually rational
three-dimensional simple ideals of connected monodromy. -/
def TernaryConjecture : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (D : StalkVariation B.M r) (z : B.X) (Γ : Subgroup (RationalChange r))
    (hg : D.atlas.monodromyGroup z ≤ Γ), Γ ≤ D.atlas.integralIdentityGroup B.smooth z →
    Γ.relIndex (D.atlas.integralGenericGroup B.smooth z) ≠ 0 → NeatLevel Γ →
    IsProperMap (D.atlas.hodgePeriodMap hg B.smooth) → HasTernaryIdeals (B := B) D.atlas →
    (maximalMembers (atypical D.atlas hg)).Finite

private theorem ternary_stalk {A : ModelObj} {r : ℕ} {V : Variation A.M r}
    (h : HasTernaryIdeals (B := A) V) :
    HasTernaryIdeals (B := A) (V.toSheaf A.smooth).toStalk.atlas := by
  obtain ⟨z, D, hD⟩ := h
  let S := V.toSheaf A.smooth
  let W := S.toStalk
  obtain ⟨E⟩ := W.atlas.exists_monodromySplit_smooth A.smooth z
  have hm : V.monodromyGroup z = W.atlas.monodromyGroup z :=
    W.splitting_monodromy S.splits_toStalk W.exists_splitting.choose_spec z
  have he : lie (V.algebraicMonodromy z) = lie (W.atlas.algebraicMonodromy z) := by
    rw [Variation.algebraicMonodromy, Variation.algebraicMonodromy, hm]
  exact ⟨z, E, (Fuchsian.SpinSquare.Dimension.TernaryIdeals.iff_of_lie_eq z he).mp hD⟩

/-- The finite cover and the extra marker parameters may be complex. -/
theorem TernaryConjecture.openPointBound (h : TernaryConjecture) (B : ModelObj)
    (W : WeightedVariation B.M 1) (hw : HasTernaryIdeals (B := B) W.V) : W.V.OpenPointBound := by
  obtain ⟨P, C, f, hf, _, _, _, hd, he, hm⟩ := W.V.exists_finite_open_connectedLevel 4
  let g := P.regular.comp hf
  let U := pullback g W
  apply (W.V.openPointBound_iff_pullback_of_dimension g hd he).mpr
  obtain ⟨x, _, hx⟩ := (U.V.group_isGreatest (whole C.X)).1
  obtain ⟨F, hF⟩ := ScalarChart.exists_patch x
  obtain ⟨v, hv, ha, hg⟩ := Legendre.NeatMarker.exists_offsets U x (fun i : ScalarChart.Index C => F.scalar x i.1)
  have hx' : x ∈ F.source v := ⟨hF, ha⟩
  letI := C.irreducible_openPart (F.open_source v) ⟨x, hx'⟩
  let z : (F.base v).X := ⟨x, hx'⟩
  obtain ⟨hk, G, hG⟩ := F.embedded v U hv z hg hx (hm x)
  have hh : HasTernaryIdeals (B := F.base v) (sum (F.family v U)).V := by
    apply sum_ternary
    intro T hT
    rcases List.mem_append.mp hT with hh | hh
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hh
      exact rankTwo _
    rw [List.mem_singleton.mp hh]
    exact (hw.pullback (B := C) g).pullback (B := F.base v) (F.regular v)
  have hb := embedded_pointBound (F.base v) (sum (F.family v U)) z hk G hG
    (fun Γ hΓ hi hj hn hp => h _ _ _ z Γ hΓ hi hj hn hp (ternary_stalk hh))
  apply (U.V.openPointBound_iff_pullback_of_dimension (F.regular v) (F.dense v) (F.dimension v)).mpr
  exact AffinePrincipal.Markers.openPointBound_of_sum (F.mem_family v U) hb

private theorem TernaryConjecture.weightZero (h : TernaryConjecture) {A : ModelObj}
    {r : ℕ} {V : Variation A.M r} (hv : HasTernaryIdeals (B := A) V) (hw : V.weight = 0) :
    V.FiniteOptima := by
  letI := A.M.noetherian
  intro S hS
  apply finite_optima_of_local_drops hS
  intro Y _
  apply OrbitLoss.boundsDrops_of_isolated V Y
  intro Z _ _ hd
  obtain ⟨P, _, _⟩ := CodimensionTest.affine_piece A Z
  let U := V.pullback P.regular
  have hu : U.weight = 0 := hw
  have hU := (hv.pullback (B := P.B) P.regular).weightOneLift hu
  obtain ⟨O, ho, hn, hb⟩ := (h.openPointBound P.B (U.weightOneLift hu) hU).representation
    (U.weightOneLift_representation hu)
  have hc := OrbitLoss.dense_preimage_piece P (fun _ ht => ht.1) hd
  obtain ⟨x, hx, he⟩ := hc.exists_mem_open ho hn
  have hf := hb x he
  rw [show U.pointOrbitRank x = V.pointOrbitRank (P.val x) from rfl,
    show U.data.a _ = _ from (V.pullback_ranks P.regular A.smooth _).2,
    ←P.regular.sdim_imageClosure_eq_of_injOn _ P.embedding.injective.injOn, P.image_of_whole] at hf
  have hg := hx.2.1
  rw [Variation.source_defect_sdim, Variation.source_defect_sdim, A.point_dim, sub_zero, Variation.domain_point] at hg
  exact (not_lt.mpr hf) (lt_sub_iff_add_lt'.mpr (lt_sub_iff_add_lt.mp hg))

theorem ternaryConjecture_iff_finiteOptima :
    TernaryConjecture ↔ ∀ (A : ModelObj) (r : ℕ) (V : Variation A.M r),
      HasTernaryIdeals (B := A) V → V.FiniteOptima := by
  constructor
  · rintro h A r V ⟨z, D, hD⟩
    apply FrozenOne.moving_square (B := A) V.asWeighted D
    obtain ⟨y, E, hE, _⟩ := full_moving hD
    have he : HasTernaryIdeals (B := A) D.moving.variation := ⟨y, E, hE⟩
    exact h.weightZero (he.external he rfl) rfl
  intro h A r D z Γ hg hi hf _ hp hv
  let V := D.atlas
  have hl := (V.arithmeticLevel_of_connected A.smooth z hi hf).domain
  rw [atypical_eq V hg A.smooth hl hp, V.atypicalBySheaf_eq, V.atypicalByDimension_eq A.smooth hg hl]
  exact (V.domainConclusion_of_finiteOptima A.smooth hg (V.domainGeometry A.smooth hg hl) (h A r V hv)).2.1.1

end
end ZilberPink.Coordinates.BKU

namespace ZilberPink.Coordinates.BKU
open Set SpinProduct AffinePrincipal WeightedVariation
noncomputable section

/-- Test all complex inputs on principal opens, with no fixed part
in the Lie algebra. The reduction uses an external square of
the induced moving adjoint to account for arbitrary fixed parts
on the original base. -/
theorem ternaryConjecture_iff_principal :
    TernaryConjecture ↔ ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0)
      (r : ℕ) (V : Variation (obj p hp).M r),
      V.weight = 0 → FullTernary (A := obj p hp) V → V.FiniteOptima := by
  rw [ternaryConjecture_iff_finiteOptima]
  constructor
  · rintro h d p hp r V _ ⟨z, D, ht, _⟩
    exact h (obj p hp) r V ⟨z, D, ht⟩
  intro h A r V hv
  apply V.finiteOptima_of_dense_pullbacks (A := A)
  intro B f hf
  obtain ⟨z, D, hD⟩ := hv.pullback (B := B) hf
  obtain ⟨d, ⟨F⟩⟩ := B.M.exists_coverProjection
  let U : Variation F.sourceModel.M r := (V.pullback hf).pullback F.sourcePiece.regular
  obtain ⟨D'⟩ := U.exists_monodromySplit_smooth F.sourceModel.smooth (Classical.arbitrary F.sourceModel.X)
  obtain ⟨_, W, E, hE, hq⟩ := F.ternary_quotient hD D'
  let C := F.targetModel.product F.targetModel
  let T : WeightedVariation C.M 0 := ⟨_, E.moving.variation.productSum E.moving.variation rfl, rfl⟩
  let H := productIso F.p F.p F.ne_zero F.ne_zero
  have ht := full_moving (A := F.targetModel) hE
  have hr : FullTernary (A := C) T.V := ht.external ht rfl
  have he := h _ _ _ _ (T.V.pullback H.inverse) T.weight (hr.pull_iso H)
  have hs := he.regular_pullback H.regular (obj _ (productPolynomial_ne_zero F.p F.p F.ne_zero F.ne_zero)).smooth
  change (pullback H.regular (pullback H.inverse T)).V.FiniteOptima at hs
  rw [pullback_eq_of_comp H.regular H.inverse C.M.regular_id T
    (funext fun x => H.map.symm_apply_apply x)] at hs
  have hu := FrozenOne.split_of_square E.moving.weighted U.asWeighted F.project_regular D' hs hq.representation
  exact ⟨F.sourcePiece, hu _ isClosed_univ⟩

end
end ZilberPink.Coordinates.BKU

namespace ZilberPink.Coordinates.BKU
open AffinePrincipal SpinProduct

/-- Only full moving systems on principal affine opens are tested.
The universal bound, allowing a separate constant for each
system, field and input, remains unproved here. -/
theorem ternaryConjecture_iff_field_bound :
    TernaryConjecture ↔ ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0) (r : ℕ)
      (V : Variation (obj p hp).M r), V.weight = 0 → FullTernary (A := obj p hp) V →
        V.IsolatedFieldBound (A := obj p hp) := by
  rw [ternaryConjecture_iff_principal]
  have he {A : ModelObj} {r : ℕ} {V : Variation A.M r} (h : FullTernary (A := A) V) :
      V.FiniteOptima ↔ V.IsolatedFieldBound (A := A) := by
    obtain ⟨z, D, ht, _⟩ := h
    exact (HasTernaryIdeals.common_field (A := A) ⟨z, D, ht⟩).criterion
  exact ⟨fun h d p hp r V hw hv => (he hv).mp (h d p hp r V hw hv),
    fun h d p hp r V hw hv => (he hv).mpr (h d p hp r V hw hv)⟩

end ZilberPink.Coordinates.BKU
