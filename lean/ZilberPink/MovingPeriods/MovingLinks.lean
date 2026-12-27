import ZilberPink.MovingPeriods.HorizontalGaps
import ZilberPink.Isolation.AlgebraicMatches
import ZilberPink.ModelConjugation.Orbits

/-!
# Transport and descent of moving quotients

Let U and V have the same weight on a smooth model. We consider
members Z on which the restricted monodromy of U realizes the
ambient orbit dimension of U and that of the pair has the same
rank as that of V. The joint orbit dimension then equals V's at
every point of Z. This equality survives conjugation after fixing
common coefficients, even if V's orbit dimension changes.

Maximal such members are special. They descend to the algebraic
numbers on models stable over that field. On a general model they
have finite orbits over one finitely generated field.

For a full, rationally simple U of maximal rank at x, a strict
dependence between U at x and V at y makes the joint rank equal
to V's rank at y. The horizontal criterion supplies the required
motion on the product. An auxiliary smooth model through y can
vary with the pair, since we project its witness to the original
product before conjugating. No simplicity or maximality is
required of V.
-/

/-! ## Monodromy of a rank-preserving representation -/

namespace ZilberPink.Coordinates
open Set WeightedVariation SpinSweep ModelConjugation
noncomputable section

variable {B : ModelObj} {w : ℤ} {U V : WeightedVariation B.M w}

/-- Equal orbit dimensions of a representation and its source on Z
force equal restricted monodromy ranks. Freeze a fiber on a smooth
piece of Z and compare the two increments there. -/
theorem Variation.LocalHodgeRepresentation.restricted_eq_of_orbit_le
    {r s : ℕ} {X : Variation B.M r} {Y : Variation B.M s}
    (h : X.LocalHodgeRepresentation Y) {Z : Subvariety B.X} (hz : X.data.a Z ≤ Y.data.a Z) :
    X.restrictedMonodromyRank (A := B) Z = Y.restrictedMonodromyRank (A := B) Z := by
  let P := AnchorSpread.piece B Z
  let T := X.pullback P.regular
  let R := Y.pullback P.regular
  let b := whole P.B.X
  let x := Classical.arbitrary P.B.X
  have hd : T.data.a b ≤ R.data.a b := by
    rw [(X.pullback_ranks P.regular B.smooth _).2, (Y.pullback_ranks P.regular B.smooth _).2,
      P.image_of_whole]
    exact hz
  have hr := h.pullback P.regular
  have he : Preserves (B := P.B) T.asWeighted R.asWeighted :=
    ⟨hr, fun W => (hr.equal_on (A := P.B) hd).1 W (le_whole W)⟩
  have hf : Preserves (B := P.B) (T.asWeighted.freeze x) (R.asWeighted.freeze x) :=
    ⟨representation_freeze he.represents x, fun W =>
      ((T.pullback_ranks (P.B.M.regular_const P.B.M x) P.B.smooth W).2.trans (he.orbit _)).trans
        (R.pullback_ranks (P.B.M.regular_const P.B.M x) P.B.smooth W).2.symm⟩
  have ha : (T.frozenPair x).data.a b = (R.frozenPair x).data.a b := (hf.plus he).orbit b
  rw [T.frozenPair_moving_rank (B := P.B) x, R.frozenPair_moving_rank (B := P.B) x] at ha
  have hx : T.pointOrbitRank x = R.pointOrbitRank x := he.point_eq x
  rw [hx] at ha
  exact add_left_cancel ha

namespace WeightedVariation

/-- The first projection moves with its full ambient rank. The
second retains the whole moving rank of the pair. -/
structure MovingQuotient (U V : WeightedVariation B.M w) (Z : Subvariety B.X) : Prop where
  left : U.V.restrictedMonodromyRank (A := B) Z = U.V.data.a (whole B.X)
  joint : (U.plus V).V.restrictedMonodromyRank (A := B) Z = V.V.restrictedMonodromyRank (A := B) Z

namespace MovingQuotient
variable {Z : Subvariety B.X}

/-- When the first factor moves with full rank it suffices to test
the quotient condition on the generic orbit dimensions. -/
theorem of_orbit (h : U.V.restrictedMonodromyRank (A := B) Z = U.V.data.a (whole B.X))
    (hz : (U.plus V).V.data.a Z ≤ V.V.data.a Z) : MovingQuotient (B := B) U V Z :=
  ⟨h, (MovingField.right U V).restricted_eq_of_orbit_le (B := B) hz⟩

theorem orbit (h : MovingQuotient (B := B) U V Z) : (U.plus V).V.data.a Z = V.V.data.a Z := by
  have hm := (Variation.plus_monodromy_bounds (B := B) U V Z).2
  rw [h.left, h.joint] at hm
  have hi := U.V.domain_mono (le_whole Z)
  have hr := (MovingField.right U V).orbit_le Z
  omega

theorem point (h : MovingQuotient (B := B) U V Z) {x : B.X} (hx : x ∈ (Z : Set B.X)) :
    (U.plus V).V.pointOrbitRank x = V.V.pointOrbitRank x := by
  have he := ((MovingField.right U V).equal_on (A := B) h.orbit.le).1
    (ZilberPink.point x) (singleton_subset_iff.mpr hx)
  simpa only [Variation.domain_point] using he

theorem envelope (h : MovingQuotient (B := B) U V Z) (hb : B.M.StableOverAlgebraics) :
    (U.plus V).V.data.a (hb.envelope Z) = V.V.data.a (hb.envelope Z) := by
  have hh := V.V.directSum_envelope_gain (B := B) U.V (V.weight.trans U.weight.symm) hb Z
  have he (W : Subvariety B.X) : (V.plus U).V.data.a W = (U.plus V).V.data.a W :=
    U.V.directSum_rank_comm (B := B) V.V (V.weight.trans U.weight.symm) W
  change (V.plus U).V.data.a _ - (V.plus U).V.data.a _ ≤ _ at hh
  rw [he, he, h.orbit, h.left, Variation.envelopeGain] at hh
  have hi := U.V.domain_mono (le_whole (hb.envelope Z))
  have hr := (MovingField.right U V).orbit_le (hb.envelope Z)
  omega

theorem parameters (U V : WeightedVariation B.M w) :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (A : Action B σ) Z,
      MovingQuotient (B := B) U V (A.var Z) ↔ MovingQuotient (B := B) U V Z := by
  obtain ⟨S, hS⟩ := invariant_monodromy (B := B) U.V
  obtain ⟨T, hT⟩ := invariant_monodromy (B := B) V.V
  obtain ⟨R, hR⟩ := invariant_monodromy (B := B) (U.plus V).V
  refine ⟨S ∪ T ∪ R, fun σ hσ A Z => ?_⟩
  have hl := hS σ (fun c hc => hσ c (by simp [hc])) A Z
  have hr := hT σ (fun c hc => hσ c (by simp [hc])) A Z
  have hj := hR σ (hσ.mono Finset.subset_union_right) A Z
  exact ⟨fun h => ⟨hl.symm.trans h.left, (hj.symm.trans h.joint).trans hr⟩,
    fun h => ⟨hl.trans h.left, (hj.trans h.joint).trans hr.symm⟩⟩

end MovingQuotient
end WeightedVariation
end
end ZilberPink.Coordinates

/-! ## Maximal members and fields of definition -/

namespace ZilberPink.Coordinates.WeightedVariation
open Set ModelConjugation
open private maximal_iff from ZilberPink.ModelConjugation.Orbits
noncomputable section
variable {B : ModelObj} {w : ℤ} {U V : WeightedVariation B.M w}
local notation "E" => whole B.X
local notation "J" => WeightedVariation.V (U.plus V)

def maximalMovingQuotients (U V : WeightedVariation B.M w) : Set (Subvariety B.X) :=
  maximalMembers {Z | MovingQuotient (B := B) U V Z}

variable {Z T : Subvariety B.X}

theorem MovingQuotient.larger (h : MovingQuotient (B := B) U V Z) (ht : Z ≤ T)
    (hj : (J).data.a T ≤ V.V.data.a T) : MovingQuotient (B := B) U V T := by
  have hm := U.V.stationary_rank_antitone (B := B) ht
  have h₁ := U.V.domain_mono ht
  have h₂ := U.V.domain_mono (le_whole T)
  have h₃ := (U.V.restrictedMonodromyRank_bounds (A := B) T).2
  dsimp only at hm
  rw [h.left] at hm
  apply MovingQuotient.of_orbit _ hj
  omega

theorem MovingQuotient.exists_maximal (h : MovingQuotient (B := B) U V Z) :
    ∃ T ∈ maximalMovingQuotients (B := B) U V, Z ≤ T := by
  have hm := sdim_strictMono B.smooth.1
  exact exists_maximal_above sdim _ (sdim E) (fun _ _ => hm.monotone (le_whole _))
    (fun _ _ _ _ hlt => hm hlt) h

theorem maximalMoving_special :
    maximalMovingQuotients (B := B) U V ⊆ (J).data.special := by
  intro Z hZ T hT he
  have h : MovingQuotient (B := B) U V Z := hZ.1
  have ha := (J).domain_eq_smooth B.smooth hT.le he.symm
  exact hZ.2 T (h.larger hT.le ((ha.symm.trans h.orbit).le.trans (V.V.domain_mono hT.le))) hT

theorem maximalMoving_arithmetic (hb : B.M.StableOverAlgebraics)
    (hz : Z ∈ maximalMovingQuotients (B := B) U V) :
    Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) := by
  have h : MovingQuotient (B := B) U V Z := hz.1
  have hm := h.larger (hb.le_envelope Z) (h.envelope hb).le
  exact (hb.envelope_eq_iff Z).mp
    ((hb.le_envelope Z).eq_or_lt.resolve_right (hz.2 _ hm)).symm

/-- Finiteness here concerns each individual conjugacy orbit. -/
theorem maximalMoving_orbits (U V : WeightedVariation B.M w) :
    ∃ S : Finset ℂ, (∀ σ, Fix σ S → Nonempty (Action B σ)) ∧
      ∀ Z ∈ maximalMovingQuotients (B := B) U V,
        (orbit B S Z).Finite ∧ orbit B S Z ⊆ maximalMovingQuotients (B := B) U V := by
  obtain ⟨S, hS⟩ := parameters_action B
  obtain ⟨R, hR⟩ := MovingQuotient.parameters (B := B) U V
  have hs : ∀ σ, Fix σ (S ∪ R) → Nonempty (Action B σ) :=
    fun σ hσ => hS σ (hσ.mono Finset.subset_union_left)
  refine ⟨S ∪ R, hs, fun Z hZ => ?_⟩
  have hi : orbit B (S ∪ R) Z ⊆ maximalMovingQuotients (B := B) U V := by
    rintro _ ⟨σ, hσ, A, rfl⟩
    exact (maximal_iff A (O := {T | MovingQuotient (B := B) U V T})
      (hR σ (hσ.mono Finset.subset_union_right) A) Z).mpr hZ
  have hc := (U.plus V).V.countable_special_smooth B.smooth ((U.plus V).V.closedTransported B.smooth)
  exact ⟨(orbit_of_countable _ hs Z (hc.mono (hi.trans maximalMoving_special))).1, hi⟩

end
end ZilberPink.Coordinates.WeightedVariation

/-! ## External products and regular projections -/

namespace ZilberPink.Coordinates.WeightedVariation
open Set ModelConjugation
noncomputable section

variable {A B : ModelObj} {w : ℤ} (U : WeightedVariation A.M w) (V : WeightedVariation B.M w)
    {z x : A.X} {y : B.X}
local notation "C" => A.product B
local notation "F" => A.M.regular_fst B.M
local notation "G" => A.M.regular_snd B.M
local notation "L" => pullback F U
local notation "R" => pullback G V
local notation "J" => WeightedVariation.V (U.externalPair (A := A) (B := B) V)
local notation "k" => U.V.data.a (whole A.X)

/-- A moving quotient through the given external pair. -/
def MovingLink (x : A.X) (y : B.X) : Prop :=
  ∃ Z : Subvariety (A.product B).X, (⟨x, y⟩ : (C).X) ∈ (Z : Set (C).X) ∧
    MovingQuotient (B := C) (L) (R) Z

namespace MovingLink

theorem of_positive
    (hf : U.V.FullMonodromyLie A.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))
    (ha : U.V.pointOrbitRank x = k) {Z : Subvariety (A.product B).X}
    (hz : (⟨x, y⟩ : (C).X) ∈ (Z : Set (C).X)) (hp : 0 < (L).V.data.p Z)
    (hr : (J).data.a Z ≤ (R).V.data.a Z) : U.MovingLink (A := A) (B := B) V x y := by
  have he : U.V.data.a ((F).imageClosure Z) = k := le_antisymm (U.V.domain_mono (le_whole _))
    ((U.V.domain_isGreatest _).2 ⟨x, subset_closure ⟨_, hz, rfl⟩, ha⟩)
  have hg : (L).V.data.a (whole (C).X) = k := le_antisymm
    ((U.V.pullback_ranks F A.smooth _).2.le.trans (U.V.domain_mono (le_whole _)))
    (((L).V.domain_isGreatest _).2 ⟨⟨x, y⟩, mem_univ _, ha⟩)
  have hq : 0 < U.V.data.p ((F).imageClosure Z) :=
    hp.trans_eq (U.V.pullback_period F A.smooth Z)
  refine ⟨Z, hz, MovingQuotient.of_orbit ?_ hr⟩
  exact (U.V.pullback_restrictedMonodromyRank (A := A) (B := C) F Z).trans
    (((U.V.restricted_rank_of_simple hs he hq).trans (hf.orbitFromMonodromy.at_point z)).trans hg.symm)

/-- The witness may be spread over any auxiliary smooth model.
The marked pair need only lie in the closure of its projection. -/
theorem of_projection
    (hf : U.V.FullMonodromyLie A.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))
    (ha : U.V.pointOrbitRank x = k) {D : ModelObj} {f : D.X → A.X} {g : D.X → B.X}
    (h : D.M.RegularInCharts A.M f) (i : D.M.RegularInCharts B.M g) (T : Subvariety D.X)
    (hz : (⟨x, y⟩ : (C).X) ∈ ((h.segreMk i).imageClosure T : Set (A.M.Product B.M)))
    (hp : 0 < (U.V.pullback h).data.p T)
    (hr : ((pullback h U).plus (pullback i V)).V.data.a T ≤ (V.V.pullback i).data.a T) :
    U.MovingLink (A := A) (B := B) V x y := by
  apply of_positive U V hf hs ha hz
  · rw [← (L).V.pullback_period (h.segreMk i) (C).smooth T]
    exact hp
  exact ((J).pullback_ranks (h.segreMk i) (C).smooth T).2.symm.trans_le
    (hr.trans_eq ((R).V.pullback_ranks (h.segreMk i) (C).smooth T).2)

theorem parameters :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (D : Action A σ) (E : Action B σ) x y,
      U.MovingLink (A := A) (B := B) V x y → U.MovingLink (A := A) (B := B) V (D.e x) (E.e y) := by
  obtain ⟨S, hS⟩ := parameters_action (C)
  obtain ⟨T, hT⟩ := MovingQuotient.parameters (B := C) (L) (R)
  obtain ⟨P, hP⟩ := parameters_map (C) A F
  obtain ⟨Q, hQ⟩ := parameters_map (C) B G
  refine ⟨S ∪ T ∪ P ∪ Q, fun σ hσ D E x y ⟨Z, hz, hm⟩ => ?_⟩
  obtain ⟨H⟩ := hS σ (fun c hc => hσ c (by simp [hc]))
  let b : (C).X := ⟨x, y⟩
  have he : H.e b = ⟨D.e x, E.e y⟩ := ProjectiveModel.Product.ext
    (hP σ (fun c hc => hσ c (by simp [hc])) H D b)
    (hQ σ (hσ.mono Finset.subset_union_right) H E b)
  exact ⟨H.var Z, he ▸ (H.mem Z b).mpr hz, (hT σ (fun c hc => hσ c (by simp [hc])) H Z).mpr hm⟩

variable {U V}

theorem orbitMatch (h : U.MovingLink (A := A) (B := B) V x y) : U.OrbitMatch (A := A) (B := B) V x y := by
  obtain ⟨Z, hz, hm⟩ := h
  exact hm.point hz

theorem envelope (h : U.MovingLink (A := A) (B := B) V x y) (hb : (C).M.StableOverAlgebraics) :
    (J).data.a (hb.envelope (point ⟨x, y⟩)) = (R).V.data.a (hb.envelope (point ⟨x, y⟩)) := by
  obtain ⟨Z, hz, hm⟩ := h
  have hi : hb.envelope (point ⟨x, y⟩) ≤ hb.envelope Z :=
    hb.envelope_le (hb.envelope_defined Z) (singleton_subset_iff.mpr (hb.le_envelope Z hz))
  exact ((MovingField.right (B := C) (L) (R)).equal_on (A := C) (hm.envelope hb).le).1 _ hi

end MovingLink
end
end ZilberPink.Coordinates.WeightedVariation

/-! ## Motion from horizontal dimensions -/

namespace ZilberPink.Coordinates.WeightedVariation
open Set OrbitLoss ModelConjugation
noncomputable section

variable {A B : ModelObj} {w : ℤ} (U : WeightedVariation A.M w) (V : WeightedVariation B.M w)
    {x z : A.X} {y : B.X}
local notation "C" => A.product B
local notation "F" => A.M.regular_fst B.M
local notation "G" => A.M.regular_snd B.M
local notation "L" => pullback F U
local notation "R" => pullback G V
local notation "J" => WeightedVariation.V (U.externalPair (A := A) (B := B) V)
local notation "k" => U.V.data.a (whole A.X)
local notation "v" => genericHorizontalRank (B := B) V.V

/-- A point quotient at maximal left rank has a special enlargement
of positive left period dimension if the two local bounds exceed
the generic horizontal dimension on the right. -/
theorem exists_positive_quotient
    (ha : U.V.pointOrbitRank x = k) (hm : U.OrbitMatch (A := A) (B := B) V x y)
    {p q : ℤ} (hp : U.V.PeriodCodimAt (B := A) x p) (hq : V.V.PeriodCodimAt (B := B) y q)
    (hh : v < p + q) :
    ∃ Z : Subvariety (A.product B).X, (⟨x, y⟩ : (C).X) ∈ (Z : Set (C).X) ∧
      Z ∈ (J).data.special ∧ 0 < (L).V.data.p Z ∧ (J).data.a Z = (R).V.data.a Z := by
  let b : (C).X := ⟨x, y⟩
  obtain ⟨Z, hZ, hi, hg⟩ := (J).exists_special_above (C).smooth.1 (point b)
  have hz : b ∈ (Z : Set (C).X) := hi rfl
  have he : (J).data.a Z = V.V.pointOrbitRank y :=
    ((J).domain_eq_smooth (C).smooth hi hg.symm).symm.trans (((J).domain_point b).trans hm)
  have ht : V.V.pointOrbitRank y ≤ (R).V.data.a Z := ((R).V.domain_isGreatest Z).2 ⟨b, hz, rfl⟩
  exact ⟨Z, hz, hZ, U.positive_left_of_horizontal (A := A) (B := B) V hZ hz hp hq (by rwa [ha, sub_self, add_zero]),
    le_antisymm (he.le.trans ht) ((MovingField.right (B := C) (L) (R)).orbit_le Z)⟩

theorem OrbitMatch.of_simple
    (hf : U.V.FullMonodromyLie A.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))
    (ha : U.V.pointOrbitRank x = k)
    (hl : (J).pointOrbitRank ⟨x, y⟩ < U.V.pointOrbitRank x + V.V.pointOrbitRank y) :
    U.OrbitMatch (A := A) (B := B) V x y := by
  let K := pullback (A.M.regular_const B.M y) V
  have hu := PairLoss.simple_increment (B := A) U K hf hs ha
  change (J).pointOrbitRank ⟨x, y⟩ - V.V.pointOrbitRank y = 0 ∨
    (J).pointOrbitRank ⟨x, y⟩ - V.V.pointOrbitRank y = k at hu
  unfold OrbitMatch
  omega

namespace MovingLink

theorem of_horizontal
    (hf : U.V.FullMonodromyLie A.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))
    (ha : U.V.pointOrbitRank x = k)
    (hl : (J).pointOrbitRank ⟨x, y⟩ < U.V.pointOrbitRank x + V.V.pointOrbitRank y)
    {p q : ℤ} (hp : U.V.PeriodCodimAt (B := A) x p) (hq : V.V.PeriodCodimAt (B := B) y q)
    (hh : v < p + q) : U.MovingLink (A := A) (B := B) V x y := by
  have hm := OrbitMatch.of_simple U V hf hs ha hl
  obtain ⟨Z, hz, _, ht, he⟩ := U.exists_positive_quotient (A := A) (B := B) V ha hm hp hq hh
  exact of_positive U V hf hs ha hz ht he.le

/-- Compute the right-hand bound on any smooth model mapping
regularly to the partner's base through the marked fiber. -/
theorem of_horizontal_model
    (hf : U.V.FullMonodromyLie A.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))
    (ha : U.V.pointOrbitRank x = k)
    (hl : (J).pointOrbitRank ⟨x, y⟩ < U.V.pointOrbitRank x + V.V.pointOrbitRank y)
    {D : ModelObj} {f : D.X → B.X} (hd : D.M.RegularInCharts B.M f) {t : D.X} (he : f t = y)
    {p q : ℤ} (hp : U.V.PeriodCodimAt (B := A) x p) (hq : (V.V.pullback hd).PeriodCodimAt (B := D) t q)
    (hh : genericHorizontalRank (B := D) (V.V.pullback hd) < p + q) :
    U.MovingLink (A := A) (B := B) V x y := by
  subst y
  let T := pullback hd V
  have hm : U.OrbitMatch (A := A) (B := D) T x t := OrbitMatch.of_simple (A := A) (B := B) U V hf hs ha hl
  obtain ⟨Z, hz, _, ht, hr⟩ := U.exists_positive_quotient (A := A) (B := D) T ha hm hp hq hh
  let h := A.M.regular_fst D.M
  let i := hd.comp (A.M.regular_snd D.M)
  exact of_projection (D := A.product D) U V hf hs ha h i Z (subset_closure ⟨_, hz, rfl⟩) ht hr.le

/-- On an arithmetic model, the zero orbit increment holds on the
whole arithmetic envelope of the diagonal input point. -/
theorem diagonal_envelope {U V : WeightedVariation B.M w} {x : B.X}
    (hm : U.MovingLink (A := B) (B := B) V x x) (hB : B.M.StableOverAlgebraics) :
    (U.plus V).V.data.a (hB.envelope (point x)) = V.V.data.a (hB.envelope (point x)) := by
  let hC : (B.product B).M.StableOverAlgebraics := B.M.stableOverAlgebraics_segre B.M hB hB
  let f : B.X → (B.product B).X := fun a => ⟨a, a⟩
  have hd : B.M.RegularInCharts (B.product B).M f := B.M.regular_id.segreMk B.M.regular_id
  have he : ∀ σ t, f (hB.act σ t) = hC.act σ (f t) := fun σ t =>
    (B.M.act_segre B.M hB hB σ (f t)).symm
  have hpt : hd.imageClosure (point x) = point (f x) := by
    apply SetLike.coe_injective
    change closure (f '' {x}) = {f x}
    rw [image_singleton, isClosed_singleton.closure_eq]
  have h := (U.externalPair (A := B) (B := B) V).V.envelopeGain_pullback (B := B.product B) (A := B) hC hB hd he (point x)
  rw [hpt] at h
  let T : Variation (B.product B).M V.r := V.V.pullback (B.M.regular_snd B.M)
  have hr := T.envelopeGain_pullback (B := B.product B) (A := B) hC hB hd he (point x)
  rw [hpt] at hr
  have hj : (U.plus V).V.envelopeGain (B := B) hB (point x) = V.V.envelopeGain (B := B) hB (point x) := by
    refine h.trans (Eq.trans ?_ hr.symm)
    unfold Variation.envelopeGain
    exact congrArg₂ (· - ·) (hm.envelope hC)
      (((U.externalPair (A := B) (B := B) V).V.domain_point (f x)).trans ((show _ = _ from hm.orbitMatch).trans (T.domain_point (f x)).symm))
  have hx : (U.plus V).V.pointOrbitRank x = V.V.pointOrbitRank x := hm.orbitMatch
  simpa only [Variation.envelopeGain, Variation.domain_point, hx, sub_left_inj] using hj

end MovingLink

/-- The field is independent of the points. The partner can have
arbitrary monodromy and arbitrary loss of individual rank. -/
theorem conjugate_external_of_one_horizontal
    (hf : U.V.FullMonodromyLie A.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z))) :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (D : Action A σ) (E : Action B σ) x y (p q : ℤ),
      U.V.pointOrbitRank x = k →
      (J).pointOrbitRank ⟨x, y⟩ < U.V.pointOrbitRank x + V.V.pointOrbitRank y →
      U.V.PeriodCodimAt (B := A) x p → V.V.PeriodCodimAt (B := B) y q → v < p + q →
      (J).pointOrbitRank ⟨D.e x, E.e y⟩ = V.V.pointOrbitRank (E.e y) := by
  obtain ⟨S, hS⟩ := MovingLink.parameters (A := A) (B := B) U V
  exact ⟨S, fun σ hσ D E x y _ _ ha hl hp hq hh => (hS σ hσ D E x y
    (MovingLink.of_horizontal (A := A) (B := B) U V hf hs ha hl hp hq hh)).orbitMatch⟩

end
end ZilberPink.Coordinates.WeightedVariation
