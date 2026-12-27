import ZilberPink.MovingPeriods.ArithmeticAnchors

/-!
# A projector bound on optima of another variation

A source optimum remains optimal on adjoining any additional
summand. Restricted monodromy projectors for the new summand
therefore have a uniform clearing denominator on these members.
-/

namespace ZilberPink.Coordinates.Dominant
open Set WeightedVariation RationalAdvance HorizontalDimension
noncomputable section
variable {B : ModelObj} {w : ℤ} (U V W : WeightedVariation B.M w) {S : Set B.X}

private theorem uniform_on_optima (hs : IsClosed S) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ (A : ModelObj) {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f),
      hf.imageClosure (whole A.X) ∈ optima U.V.data.e (inside S) →
      ∀ x : A.X, d ∈ clears (V.V.pullback hf) x (mon (V.V.pullback hf) x) := by
  obtain ⟨d, hd, h⟩ := uniform_right_denominator (B := B) U.V V.V (U.weight.trans V.weight.symm) hs
  exact ⟨d, hd, fun A _ f ho x => h A f (source_optima_subset_weak (B := B) (U.plus V).V _
    ((MovingField.left U V).optima_subset B.smooth _ ho)) x⟩

/-- The variation defining optimality need not represent the
two summands whose joint Lie denominator is being estimated. -/
theorem linear_bound_on_optima (hs : IsClosed S) :
    ∃ C : ℕ, ∀ Z ∈ optima U.V.data.e (inside S), V.V.RestrictedFull (B := B) Z →
      lieDenominator (B := B) (V.plus W).V Z ≤ C * lieDenominator (B := B) W.V Z := by
  obtain ⟨d, hd, h₁⟩ := uniform_on_optima U (V.plus W) hs
  obtain ⟨b, hb, h₂⟩ := uniform_on_optima U W hs
  refine ⟨(d * b).natAbs, fun Z hz hfull => ?_⟩
  let A := AnchorSpread.piece B Z
  let L := V.V.pullback A.regular
  let K := W.V.pullback A.regular
  have hw : V.V.weight = W.V.weight := V.weight.trans W.weight.symm
  let J := L.directSum K hw
  obtain ⟨y, _, hy⟩ := (J.group_isGreatest (whole A.B.X)).1
  have hy' : A.val y ∈ (Z : Set B.X) := (A.range_val.subset (mem_range_self y)).2
  have hg : (V.plus W).V.dimPointLie (A.val y) = (V.plus W).V.data.g Z := by
    have h := ((V.plus W).V.pullback_ranks A.regular B.smooth (whole A.B.X)).1
    rw [A.image_of_whole] at h
    exact hy.trans h
  have hg' : W.V.dimPointLie (A.val y) = W.V.data.g Z := by
    have h := (W.V.pullback_ranks A.regular B.smooth (whole A.B.X)).1
    rw [A.image_of_whole] at h
    exact (right_max (B := A.B) L K hw y hy).trans h
  let P := W.V.gradingProjector (A.val y)
  obtain ⟨t, ht, hi, he⟩ := (least_at_max W.V hy' hg' P).1
  have hz' : A.regular.imageClosure (whole A.B.X) ∈ optima U.V.data.e (inside S) :=
    A.image_of_whole.symm ▸ hz
  obtain ⟨F, hF⟩ := clears_joint (B := A.B) L K hw y
    ((V.V.restrictedFull_iff A.regular A.image_of_whole y).mp hfull) hy
    (h₁ A.B A.regular hz' y) (h₂ A.B A.regular hz' y) ⟨P, hi⟩
  exact lieDenominator_le (V.plus W).V ⟨A.val y, hy', hg, F, d * b * t, mul_ne_zero (mul_ne_zero hd hb) ht, hF,
    by rw [Int.natAbs_mul, he]⟩

end
end ZilberPink.Coordinates.Dominant

/-!
## Losing at most one dimension on the partner

Full restricted monodromy may be tested on a represented system.
A frozen optimum still gains orbit rank in every strict enlargement
if the discarded factors cost at most one unit of the rank gain.
-/

namespace ZilberPink.Coordinates.Dominant
open Set WeightedVariation ModelConjugation RationalAdvance RankSections
open private projections witness from ZilberPink.MovingPeriods.PartnerBound
noncomputable section

variable {B : ModelObj} {w : ℤ} (W V : WeightedVariation B.M w)
    (hv : W.V.LocalHodgeRepresentation V.V) (hb : B.M.StableOverAlgebraics)
local notation "D" => B.product B
local notation "F" => B.M.regular_fst B.M
local notation "G" => B.M.regular_snd B.M
local notation "J" => W.externalPair (A := B) (B := B) W

private theorem maximal_rep {A : ModelObj} {r s : ℕ} {K : Variation A.M r} {L : Variation A.M s}
    (h : K.LocalHodgeRepresentation L) {x : A.X} {Y : Subvariety A.X}
    (hx : x ∈ (Y : Set A.X)) (hr : K.data.a Y = K.pointOrbitRank x) :
    L.dimPointLie x = L.data.g Y := by
  have hi : point x ≤ Y := singleton_subset_iff.mpr hx
  have ht := h.increment A.smooth hi
  have hl := L.domain_mono hi
  rw [Variation.domain_point, Variation.domain_point, hr] at ht
  rw [Variation.domain_point] at hl
  exact L.group_of_max_orbit_smooth A.smooth hx (by omega)

include hv in
theorem envelope_bound_partial (u : B.X) (T : Subvariety B.X) :
    ∃ N : ℕ, ∀ x ∈ optimalPoints (W.V.frozenPair u) T, hb.envelope (point x) ≤ T →
      (J).V.envelopeGain (B := D) (square_stable hb) (point (Secants.pair B u x)) = 0 →
      V.V.RestrictedFull (B := B) (hb.envelope (point x)) →
      lieDenominator (B := B) (V.plus (W.freeze u)).V (point x) ≤ N := by
  let S := hb.envelope (point u)
  let L : WeightedVariation (D).M w := pullback F W
  let R : WeightedVariation (D).M w := pullback G V
  let K := (R.plus L).V
  have hl : (J).V.LocalHodgeRepresentation L.V := MovingField.left L (pullback G W)
  have hk : (J).V.LocalHodgeRepresentation K := representation_pair
    ((MovingField.right L (pullback G W)).trans (hv.pullback G)) hl
  obtain ⟨C, hC⟩ := linear_bound_on_optima (B := D) (J) R L (rectangle_closed S T)
  refine ⟨C * lieDenominator (B := B) W.V (point u), fun x hx hy hg hh => ?_⟩
  let z := Secants.pair B u x
  let Z := (square_stable hb).envelope (point z)
  have hz : z ∈ (Z : Set (D).X) := (square_stable hb).le_envelope (point z) rfl
  obtain ⟨hf, hs⟩ := projections hb u x
  obtain ⟨hZ, hr⟩ := witness hb W hy hg
  have hop := (optimal_joint W hx hz hZ hf hr).1
  have ha : R.V.RestrictedFull (B := D) Z :=
    (V.V.pullback_restrictedFull (A := D) (B := B) G Z).mpr (hs.symm ▸ hh)
  have h : lieDenominator (B := D) K Z ≤ C * lieDenominator (B := D) L.V Z := hC Z hop ha
  have h₁ := maximal_rep (A := D) hk hz hr
  have h₂ := maximal_rep (A := D) hl hz hr
  let P := (V.plus (W.freeze u)).V.gradingProjector x
  let Q := W.V.gradingProjector u
  have he : lieDenominator (B := D) K Z = lieDenominator (B := B) (V.plus (W.freeze u)).V (point x) :=
    (least_at_max (B := D) K hz h₁ P).unique (point_least (B := B) (V.plus (W.freeze u)).V x P)
  have he' : lieDenominator (B := D) L.V Z = lieDenominator (B := B) W.V (point u) :=
    (least_at_max (B := D) L.V hz h₂ Q).unique (point_least (B := B) W.V u Q)
  rwa [he, he'] at h

include hv in
theorem finite_partial_partners (u : B.X) (T : Subvariety B.X) :
    let U := W.V.frozenPair u
    let K := (V.plus (W.freeze u)).V
    {x ∈ optimalPoints U T | hb.envelope (point x) ≤ T ∧
      (J).V.envelopeGain (B := D) (square_stable hb) (point (Secants.pair B u x)) = 0 ∧
      V.V.RestrictedFull (B := B) (hb.envelope (point x)) ∧
      U.data.a T - U.pointOrbitRank x ≤ K.data.a T - K.pointOrbitRank x + 1}.Finite := by
  intro U K
  let S := {x ∈ optimalPoints U T | hb.envelope (point x) ≤ T ∧
    (J).V.envelopeGain (B := D) (square_stable hb) (point (Secants.pair B u x)) = 0 ∧
    V.V.RestrictedFull (B := B) (hb.envelope (point x)) ∧
    U.data.a T - U.pointOrbitRank x ≤ K.data.a T - K.pointOrbitRank x + 1}
  have hr : U.LocalHodgeRepresentation K :=
    representation_pair ((MovingField.right (W.freeze u) W).trans hv) (MovingField.left (W.freeze u) W)
  obtain ⟨N, hN⟩ := envelope_bound_partial W V hv hb u T
  have hf : ((fun x : B.X => point x) '' S).Finite := by
    apply finite_with_rank_gains (B := B) K T.isClosed (N := N)
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.1.1
    · rintro _ ⟨x, hx, rfl⟩ Z hZ hlt
      have h := hx.1.2 Z hZ hlt
      rw [Variation.source_defect_point, Variation.source_defect_sdim] at h
      have hd := sdim_strictMono B.smooth.1 hlt
      rw [B.point_dim] at hd
      have hk := hr.increment B.smooth (show Z ≤ T from hZ)
      have hi := hx.2.2.2.2
      rw [Variation.domain_point]
      omega
    rintro _ ⟨x, hx, rfl⟩
    exact hN x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1
  have hi : Function.Injective (fun x : B.X => point x) := fun _ _ eq =>
    singleton_injective (congrArg (fun Z : Subvariety B.X => (Z : Set B.X)) eq)
  exact hf.of_finite_image hi.injOn

end
end ZilberPink.Coordinates.Dominant

/-! ## A stationary contribution and a residual factor of orbit rank at most one -/

namespace ZilberPink.Coordinates.FrozenOne
open Set RankSections WeightedVariation ModelConjugation Dominant
noncomputable section
variable {B : ModelObj} {w : ℤ} (W V R C : WeightedVariation B.M w)
    (hv : W.V.LocalHodgeRepresentation V.V) (hr : (V.plus R).V.LocalHodgeRepresentation W.V)
local notation "D" => B.product B
local notation "J" => WeightedVariation.V (W.externalPair (A := B) (B := B) W)

include hv hr in
private theorem omission_cost (Y : Subvariety B.X) (u x : B.X) :
    let U := W.V.frozenPair u
    let K := (V.plus (W.freeze u)).V
    U.data.a Y - U.pointOrbitRank x ≤ K.data.a Y - K.pointOrbitRank x + R.V.data.a Y := by
  intro U K
  let F := W.freeze u
  let T := V.plus F
  have ha : U.LocalHodgeRepresentation K :=
    representation_pair ((MovingField.right F W).trans hv) (MovingField.left F W)
  have hb : (T.plus R).V.LocalHodgeRepresentation U := by
    have ht := MovingField.left T R
    exact representation_pair (ht.trans (MovingField.right V F))
      ((representation_pair (ht.trans (MovingField.left V F)) (MovingField.right T R)).trans hr)
  have h₁ := ha.orbit_le (point x)
  rw [Variation.domain_point, Variation.domain_point] at h₁
  have h₂ : U.data.a Y ≤ K.data.a Y + R.V.data.a Y :=
    (hb.orbit_le Y).trans (T.V.directSum_domain_le R.V (T.weight.trans R.weight.symm) Y)
  omega

include hv hr in
/-- Only the represented moving system needs full monodromy over
the point envelope. The residual is tested once on the entire input. -/
theorem finite_stationary_omitted (hc : C.V.data.p (whole B.X) = 0) (hb : B.M.StableOverAlgebraics)
    (hs : PairDrop.SquareSpecials (B := B) W) (Y : Subvariety B.X) (hrank : R.V.data.a Y ≤ 1) :
    {x ∈ optimalPoints (W.plus C).V Y |
      hb.envelope (point x) ≤ Y ∧ V.V.RestrictedFull (B := B) (hb.envelope (point x))}.Finite := by
  let S := {x ∈ optimalPoints (W.plus C).V Y |
    hb.envelope (point x) ≤ Y ∧ V.V.RestrictedFull (B := B) (hb.envelope (point x))}
  obtain ⟨F, _, hfin, hcover⟩ := exists_finite_samples W C hc S
  refine (hfin.biUnion (fun u _ => finite_partial_partners W V hv hb u Y)).subset fun x hx => ?_
  obtain ⟨u, hu, hx'⟩ := hcover (inside (Y : Set B.X)) (point x) hx.1 ⟨x, rfl, hx⟩
  refine mem_iUnion₂.mpr ⟨u, hu, hx', hx.2.1, ?_, hx.2.2, ?_⟩
  · have h : (W.V.productSum W.V rfl).ArithmeticSpecials (B := D) := hs
    have he (T : Subvariety (D).X) : (J).data.a T = (W.V.productSum W.V rfl).data.a T :=
      Variation.directSum_rank_comm (B := D) (W.V.pullback (B.M.regular_snd B.M))
        (W.V.pullback (B.M.regular_fst B.M)) rfl T
    exact sub_eq_zero.mpr ((he _).trans ((h.domain_envelope (square_stable hb) _).trans (he _).symm))
  exact (omission_cost W V R hv hr Y u x).trans (add_le_add_right hrank _)

end
end ZilberPink.Coordinates.FrozenOne

/-!
## Discarding one algebraic coordinate

The omitted slot can contribute one orbit dimension, and need
not satisfy a denominator bound. All other slots dominate
their base on the arithmetic envelope.
-/

namespace ZilberPink.Coordinates.ModelObj
open Set WeightedVariation SpinProduct RankSections
noncomputable section
variable (D B : ModelObj) {w : ℤ} (W : WeightedVariation B.M w)
    (hD : D.M.StableOverAlgebraics) (hB : B.M.StableOverAlgebraics) (k : ℕ)
local notation "P" => D.power B k
local notation "hP" => D.power_stable B hD hB k
local notation "J" => D.joint B W k

include hD hB in
private theorem finite_omit_slot (hf : FullTernary (A := B) W.V) (hd : sdim (whole B.X) ≤ 1)
    (C : WeightedVariation (P).M w) (hc : C.V.data.p (whole (P).X) = 0)
    (Y : Subvariety (P).X) (hy : Chow.DefinedOverAlgebraics (P).M.chow (Y : Set (P).X))
    (i : Fin k) (hR : W.V.data.a ((D.slot_regular B k i).imageClosure Y) ≤ 1) :
    {x ∈ optimalPoints ((J).plus C).V Y | ∀ j ≠ i, ¬ B.M.AlgebraicPoint (D.slot B k j x)}.Finite := by
  let F : Fin k → WeightedVariation (P).M w := fun j => pullback (D.slot_regular B k j) W
  let V := (Finset.univ.erase i).toList.map F
  let L := sum V
  have hv : (J).V.LocalHodgeRepresentation L.V := by
    apply representation_sum
    intro U hU
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hU
    exact (quotient_of_mem (show F j ∈ D.slotList B W k from List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)).representation
  have hr : (L.plus (F i)).V.LocalHodgeRepresentation (J).V := by
    apply representation_sum
    intro U hU
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hU
    by_cases he : j = i
    · subst j
      exact MovingField.right L (F i)
    have hj : F j ∈ V := List.mem_map.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨he, Finset.mem_univ _⟩), rfl⟩
    exact (MovingField.left L (F i)).trans (quotient_of_mem hj).representation
  have ht := D.joint_fullTernary B W hf k
  have hs : PairDrop.SquareSpecials (B := P) (J) :=
    (ht.external ht rfl).arithmetic (Dominant.square_stable (hP))
  have hr' : (F i).V.data.a Y ≤ 1 := (W.V.pullback_ranks (D.slot_regular B k i) B.smooth Y).2.le.trans hR
  have h := FrozenOne.finite_stationary_omitted (J) L (F i) C hv hr hc (hP) hs Y hr'
  obtain ⟨z, _, _, hz⟩ := hf
  refine h.subset fun x hx => ⟨hx.1, (hP).envelope_le hy hx.1.1, ?_⟩
  apply Variation.RestrictedFull.sum_of_full
  intro U hU
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hU
  have hji := (Finset.mem_erase.mp (Finset.mem_toList.mp hj)).1
  let u := D.slot B k j x
  have hu : hB.envelope (point u) = whole B.X := by
    by_contra hn
    obtain ⟨v, hv'⟩ := eq_point_of_lt_curve B.smooth.1 hd hn
    have hm : point u ≤ point v := (hB.le_envelope (point u)).trans_eq hv'
    have he : u = v := hm rfl
    rw [← he] at hv'
    exact hx.2 j hji ((hB.singleton_iff_algebraicPoint u).mp ((hB.envelope_eq_iff _).mp hv'))
  apply (W.V.pullback_restrictedFull (A := P) (B := B) (D.slot_regular B k j) _).mpr
  rw [D.envelope_slot B hD hB k j, hu]
  exact Dominant.restricted_whole W hz

include hD hB in
theorem finite_one_algebraic_slot (hf : FullTernary (A := B) W.V) (hd : sdim (whole B.X) ≤ 1)
    (hr : W.V.data.a (whole B.X) ≤ 1) (C : WeightedVariation (P).M w) (hc : C.V.data.p (whole (P).X) = 0)
    (Y : Subvariety (P).X) (hy : Chow.DefinedOverAlgebraics (P).M.chow (Y : Set (P).X)) :
    {x ∈ optimalPoints ((J).plus C).V Y | {i | B.M.AlgebraicPoint (D.slot B k i x)}.Subsingleton}.Finite := by
  have h₀ := D.finite_transcendental_slots B W hD hB k hf hd C hc Y hy
  have h₁ := finite_iUnion fun i : Fin k => finite_omit_slot D B W hD hB k hf hd C hc Y hy i
    ((W.V.domain_mono (le_whole _)).trans hr)
  refine (h₀.union h₁).subset fun x hx => ?_
  by_cases h : ∃ i, B.M.AlgebraicPoint (D.slot B k i x)
  · obtain ⟨i, hi⟩ := h
    exact .inr (mem_iUnion.mpr ⟨i, hx.1, fun j hn hj => hn (hx.2 hj hi)⟩)
  exact .inl ⟨hx.1, fun i hi => h ⟨i, hi⟩⟩

end
end ZilberPink.Coordinates.ModelObj

/-!
## A stationary variation on a Legendre power

At most one parameter may be algebraic. The input is any
irreducible subvariety defined over the algebraic numbers.
No CM condition or bound on the degree of the exceptional
coordinate is needed.
-/

namespace ZilberPink.Coordinates.ModelObj
open Set WeightedVariation SpinProduct RankSections
noncomputable section
variable (B : ModelObj) {w : ℤ} (W : WeightedVariation B.M w)
    (hB : B.M.StableOverAlgebraics) (k : ℕ)
local notation "P" => origin.power B k
local notation "J" => origin.joint B W k

include hB in
theorem finite_ternary_one_algebraic_slot (ht : HasTernaryIdeals (B := B) W.V)
    (hd : sdim (whole B.X) ≤ 1) (hr : W.V.data.a (whole B.X) ≤ 1)
    (C : WeightedVariation (P).M w) (hc : C.V.data.p (whole (P).X) = 0)
    (Y : Subvariety (P).X) (hy : Chow.DefinedOverAlgebraics (P).M.chow (Y : Set (P).X)) :
    {x ∈ optimalPoints ((J).plus C).V Y | {i | B.M.AlgebraicPoint (origin.slot B k i x)}.Subsingleton}.Finite := by
  obtain ⟨z, D, ht⟩ := ht
  have ha : D.moving.weighted.V.data.a (whole B.X) ≤ 1 :=
    ((W.V.endSubsystem_representation B.smooth z D.moving).orbit_le _).trans hr
  exact B.finite_power_moving_transfer W k D C hc Y _ fun A hA =>
    origin.finite_one_algebraic_slot B D.moving.weighted origin_stable hB k (full_moving ht) hd ha A hA Y hy

end
end ZilberPink.Coordinates.ModelObj

namespace ZilberPink.Legendre.Factors
open Coordinates AffineLine ModelObj RankSections Fuchsian.SpinSquare.Dimension
noncomputable section

/-- Only finitely many stationary optima on an arithmetic input
in a Legendre power have at most one algebraic coordinate. -/
theorem finite_stationary_one_algebraic_slot (k : ℕ)
    (C : WeightedVariation (origin.power line k).M 1) (hc : C.V.data.p (whole (origin.power line k).X) = 0)
    (Y : Subvariety (origin.power line k).X)
    (hy : Chow.DefinedOverAlgebraics (origin.power line k).M.chow (Y : Set (origin.power line k).X)) :
    {x ∈ optimalPoints ((origin.joint line standard k).plus C).V Y |
      {i | IsAlgebraic ℚ (coord (origin.slot line k i x))}.Subsingleton}.Finite := by
  let u := Classical.arbitrary line.X
  obtain ⟨D⟩ := standard.V.exists_monodromySplit_smooth line.smooth u
  have ht : SpinProduct.HasTernaryIdeals (B := line) standard.V :=
    ⟨u, D, TernaryIdeals.of_small (A := line) D (.inl (by change 2 ≤ 3; decide))⟩
  have hr : standard.V.data.a (whole line.X) ≤ 1 := by
    simpa only [Nat.card_fin, Nat.cast_one] using standardParameters.domain_le_card (whole line.X)
  have h := line.finite_ternary_one_algebraic_slot standard stable_line k ht (sdim_whole twice).le hr C hc Y hy
  refine h.subset fun x hx => ⟨hx.1, ?_⟩
  have ha (i) (hi : line.M.AlgebraicPoint (origin.slot line k i x)) : IsAlgebraic ℚ (coord (origin.slot line k i x)) :=
    (singleton_defined_iff stable_line _).mp ((stable_line.singleton_iff_algebraicPoint _).mpr hi)
  exact fun i hi j hj => hx.2 (ha i hi) (ha j hj)

end
end ZilberPink.Legendre.Factors
