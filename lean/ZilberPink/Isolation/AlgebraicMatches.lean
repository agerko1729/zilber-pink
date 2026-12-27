import ZilberPink.MovingPeriods.HorizontalMatches
import ZilberPink.BKUJointGain
import ZilberPink.BKUAnchorProjection
import ZilberPink.BKUAnchorSpecials
import ZilberPink.SPArithmetic
import ZilberPink.Isolation.PairLinks
import ZilberPink.BKUAnchorPoint

/-!
# Fields of definition of moving matches

When the product model is stable over the algebraic numbers, the
correspondence containing the match descends to that field. The
argument bounds the change of orbit dimension on taking its arithmetic
envelope. The point itself need not be defined over the algebraic numbers.
-/

namespace ZilberPink.Coordinates.WeightedVariation
open Set OrbitLoss ModelConjugation
noncomputable section

variable {A B : ModelObj} {w : ℤ} (U : WeightedVariation A.M w) (V : WeightedVariation B.M w)
    {z x : A.X} {t y : B.X}
local notation "C" => A.product B
local notation "F" => A.M.regular_fst B.M
local notation "G" => A.M.regular_snd B.M
local notation "J" => WeightedVariation.V (U.externalPair (A := A) (B := B) V)
local notation "L" => WeightedVariation.pullback F U
local notation "R" => WeightedVariation.pullback G V
local notation "k" => U.V.data.a (whole A.X)
local notation "l" => V.V.data.a (whole B.X)

section
variable {U V}

theorem MonodromyAgreement.envelope_gain
    {Z : Subvariety (A.product B).X} (h : U.MonodromyAgreement V Z) (hc : (C).M.StableOverAlgebraics) :
    (J).envelopeGain (B := C) hc Z = 0 := by
  have hl : (L).V.data.a (hc.envelope Z) ≤ k :=
    (U.V.pullback_ranks F A.smooth _).2.le.trans (U.V.domain_mono (le_whole _))
  have hr : (R).V.data.a (hc.envelope Z) ≤ l :=
    (V.V.pullback_ranks G B.smooth _).2.le.trans (V.V.domain_mono (le_whole _))
  have hh := (L).V.directSum_envelope_gain (B := C) (R).V ((L).weight.trans (R).weight.symm) hc Z
  exact le_antisymm (hh.trans (add_nonpos (sub_nonpos.mpr (hl.trans_eq h.ranks.1.symm))
    (sub_nonpos.mpr (hr.trans_eq h.right.symm)))) ((J).envelopeGain_nonneg (B := C) hc Z)

end

/-- The matched pair lies on a special correspondence over the
algebraic numbers. Its two restricted monodromy ranks and joint
orbit dimension are maximal for each individual system. -/
theorem exists_arithmetic_horizontal_match
    (hf : U.V.FullMonodromyLie A.smooth z) (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))
    (hg : V.V.FullMonodromyLie B.smooth t) (ht : NoProperRationalIdeal (lieSpace (V.V.rational_algebraicMonodromy t)))
    (hc : (C).M.StableOverAlgebraics)
    (ha : U.V.pointOrbitRank x = k) (hb : V.V.pointOrbitRank y = l)
    (hl : (J).pointOrbitRank ⟨x, y⟩ < U.V.pointOrbitRank x + V.V.pointOrbitRank y)
    {p q : ℤ} (hp : U.V.PeriodCodimAt (B := A) x p) (hq : V.V.PeriodCodimAt (B := B) y q)
    (hh : min (pointHorizontalRank (B := A) U.V x) (pointHorizontalRank (B := B) V.V y) < p + q) :
    ∃ Z : Subvariety (A.product B).X, (⟨x, y⟩ : (A.product B).X) ∈ (Z : Set (A.product B).X) ∧
      Z ∈ (J).data.special ∧ Chow.DefinedOverAlgebraics (C).M.chow (Z : Set (C).X) ∧
        U.MonodromyAgreement V Z := by
  obtain ⟨Z, hz, hZ, hm⟩ := U.exists_monodromyAgreement (A := A) (B := B) V hf hs hg ht ha hb hl hp hq hh
  have hY : Z ∈ (J).pathSpecial := by rwa [(J).pathSpecial_eq_smooth (C).smooth]
  exact ⟨Z, hz, hZ, ((J).pathSpecial_defined_iff_envelope (B := C) hc hY).mpr
    (sub_eq_zero.mp (hm.envelope_gain hc)), hm⟩

theorem external_gain_of_horizontal
    (hf : U.V.FullMonodromyLie A.smooth z) (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))
    (hg : V.V.FullMonodromyLie B.smooth t) (ht : NoProperRationalIdeal (lieSpace (V.V.rational_algebraicMonodromy t)))
    (hc : (C).M.StableOverAlgebraics)
    (ha : U.V.pointOrbitRank x = k) (hb : V.V.pointOrbitRank y = l)
    (hl : (J).pointOrbitRank ⟨x, y⟩ < U.V.pointOrbitRank x + V.V.pointOrbitRank y)
    {p q : ℤ} (hp : U.V.PeriodCodimAt (B := A) x p) (hq : V.V.PeriodCodimAt (B := B) y q)
    (hh : min (pointHorizontalRank (B := A) U.V x) (pointHorizontalRank (B := B) V.V y) < p + q) :
    (J).envelopeGain (B := C) hc (point ⟨x, y⟩) = 0 := by
  obtain ⟨Z, hz, _, hZ, hm⟩ := U.exists_arithmetic_horizontal_match (A := A) (B := B) V hf hs hg ht hc ha hb hl hp hq hh
  let b : (C).X := ⟨x, y⟩
  have hd : (J).data.a Z = (J).data.a (point b) :=
    hm.ranks.2.2.1.trans (((J).domain_point b).trans ((hm.points hz).1.trans ha)).symm
  have hi : hc.envelope (point b) ≤ Z := hc.envelope_le hZ (singleton_subset_iff.mpr hz)
  exact le_antisymm (sub_nonpos.mpr (((J).domain_mono hi).trans_eq hd))
    ((J).envelopeGain_nonneg (B := C) hc _)

/-- Diagonal pullback works even if the joint period dimension drops
on restriction from the product to the diagonal. -/
theorem pair_gain_of_horizontal (U V : WeightedVariation B.M w) {z t x : B.X}
    (hf : U.V.FullMonodromyLie B.smooth z) (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))
    (hg : V.V.FullMonodromyLie B.smooth t) (ht : NoProperRationalIdeal (lieSpace (V.V.rational_algebraicMonodromy t)))
    (hB : B.M.StableOverAlgebraics)
    (ha : U.V.pointOrbitRank x = U.V.data.a (whole B.X)) (hb : V.V.pointOrbitRank x = V.V.data.a (whole B.X))
    (hl : (U.plus V).V.pointOrbitRank x < U.V.pointOrbitRank x + V.V.pointOrbitRank x)
    {p q : ℤ} (hp : U.V.PeriodCodimAt (B := B) x p) (hq : V.V.PeriodCodimAt (B := B) x q)
    (hh : min (pointHorizontalRank (B := B) U.V x) (pointHorizontalRank (B := B) V.V x) < p + q) :
    (U.plus V).V.envelopeGain (B := B) hB (point x) = 0 := by
  let hC : (B.product B).M.StableOverAlgebraics := B.M.stableOverAlgebraics_segre B.M hB hB
  let f : B.X → (B.product B).X := fun u => ⟨u, u⟩
  have hd : B.M.RegularInCharts (B.product B).M f := B.M.regular_id.segreMk B.M.regular_id
  have he : ∀ σ t, f (hB.act σ t) = hC.act σ (f t) := fun σ t =>
    (B.M.act_segre B.M hB hB σ (f t)).symm
  have hpt : hd.imageClosure (point x) = point (f x) := by
    apply SetLike.coe_injective
    change closure (f '' {x}) = {f x}
    rw [image_singleton, isClosed_singleton.closure_eq]
  have h := (U.externalPair (A := B) (B := B) V).V.envelopeGain_pullback (B := B.product B) (A := B) hC hB hd he (point x)
  rw [hpt] at h
  exact h.trans (U.external_gain_of_horizontal (A := B) (B := B) V hf hs hg ht hC ha hb hl hp hq hh)

end
end ZilberPink.Coordinates.WeightedVariation

/-!
## Algebraicity of optimal points from pairwise matches

Work on a smooth model stable over the algebraic numbers, with a
closed input defined over that field. On the arithmetic envelope of
a point, one can discard individually maximal simple factors if every
new dependence involving them extends over the envelope. Horizontal
dimension bounds supply that extension for a pair of maximal simple
factors. Dependencies already present on the input need no estimate.
-/

namespace ZilberPink.Coordinates.PairLoss
open Set OrbitLoss WeightedVariation
noncomputable section

variable {B : ModelObj} {w : ℤ} {z x : B.X} {Y : Subvariety B.X}
local notation "W" => WeightedVariation B.M w
local notation "E" => whole B.X

/-- Full monodromy without proper nonzero rational ideals, and
maximal individual point orbit dimension. -/
abbrev SimpleMaximalAt (U : W) (z x : B.X) : Prop :=
  U.V.FullMonodromyLie B.smooth z ∧ NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)) ∧
    U.V.pointOrbitRank x = U.V.data.a E

/-- Codimensions of contracted members force a point match on
the external product to have a moving enlargement. -/
def HorizontalLinkAt (U V : W) (x : B.X) : Prop :=
  ∃ p q : ℤ, U.V.PeriodCodimAt (B := B) x p ∧ V.V.PeriodCodimAt (B := B) x q ∧
    min (pointHorizontalRank (B := B) U.V x) (pointHorizontalRank (B := B) V.V x) < p + q

variable (hb : B.M.StableOverAlgebraics)
local notation "K" => hb.envelope (point x)

private theorem link_on_envelope {U V : W} (hu : SimpleMaximalAt (B := B) U z x)
    (hv : SimpleMaximalAt (B := B) V z x)
    (hl : (U.plus V).V.pointOrbitRank x < U.V.pointOrbitRank x + V.V.pointOrbitRank x)
    (hh : HorizontalLinkAt (B := B) U V x) :
    (U.plus V).V.data.a K ≤ V.V.data.a K := by
  obtain ⟨p, q, hp, hq, hr⟩ := hh
  have he := U.pair_gain_of_horizontal (B := B) V hu.1 hu.2.1 hv.1 hv.2.1 hb hu.2.2 hv.2.2 hl hp hq hr
  have hm := simple_increment (B := B) U V hu.1 hu.2.1 hu.2.2
  have hj : (U.plus V).V.pointOrbitRank x = V.V.pointOrbitRank x := by
    rw [← hu.2.2] at hm
    omega
  rw [sub_eq_zero.mp he, Variation.domain_point, hj, ← V.V.domain_point]
  exact V.V.domain_mono (hb.le_envelope _)

/-- After discarding the first list, the remaining list gives a
sharp upper bound on the gain. This step needs no assumption about
the origin of the pair inequalities on the envelope. -/
theorem gain_le_of_simple_links (D T : List W)
    (hf : ∀ U ∈ D, SimpleMaximalAt (B := B) U z x)
    (hl : ∀ U ∈ D, ∀ V ∈ D ++ T,
      (U.plus V).V.pointOrbitRank x < U.V.pointOrbitRank x + V.V.pointOrbitRank x →
      (U.plus V).V.data.a K ≤ V.V.data.a K) :
    (sum (D ++ T)).V.envelopeGain (B := B) hb (point x) ≤ (sum T).V.envelopeGain (B := B) hb (point x) := by
  obtain ⟨y, hy, he⟩ := ((sum (D ++ T)).V.domain_isGreatest K).1
  have hxy : point y ≤ K := singleton_subset_iff.mpr hy
  have h := rank_change_le_of_simple_links (B := B) (x := x) (y := y) D T hf fun U hU V hV hp => by
    have ha := ((MovingField.right U V).equal_on (A := B) (hl U hU V hV hp)).1 _ hxy
    simpa only [Variation.domain_point] using ha
  have ht : (sum T).V.pointOrbitRank y ≤ (sum T).V.data.a K :=
    ((sum T).V.domain_isGreatest K).2 ⟨y, hy, rfl⟩
  simp only [Variation.envelopeGain, Variation.domain_point]
  omega

/-- The order and multiplicity of the residual factors are immaterial.
A partner in the residual list needs to be maximal and simple only
when the input and point ranks exhibit a new dependence. -/
theorem gain_eq_of_horizontal_links (L D T : List W)
    (he : ∀ U, U ∈ L ↔ U ∈ D ++ T)
    (hY : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X)) (hx : x ∈ (Y : Set B.X))
    (hf : ∀ U ∈ D, SimpleMaximalAt (B := B) U z x)
    (hh : ∀ U ∈ D, ∀ V ∈ L, V.V.data.a Y < (U.plus V).V.data.a Y →
      (U.plus V).V.pointOrbitRank x < U.V.pointOrbitRank x + V.V.pointOrbitRank x →
      SimpleMaximalAt (B := B) V z x ∧ HorizontalLinkAt (B := B) U V x) :
    (sum L).V.envelopeGain (B := B) hb (point x) = (sum T).V.envelopeGain (B := B) hb (point x) := by
  have hK : K ≤ Y := hb.envelope_le hY (singleton_subset_iff.mpr hx)
  have hR : (sum (D ++ T)).V.LocalHodgeRepresentation (sum L).V :=
    representation_sum _ fun U hU => (quotient_of_mem ((he U).mp hU)).representation
  have hS : (sum L).V.LocalHodgeRepresentation (sum T).V :=
    representation_sum _ fun U hU => (quotient_of_mem ((he U).mpr (List.mem_append_right D hU))).representation
  refine le_antisymm ((hR.gain_le_of_representation hb _).trans (gain_le_of_simple_links hb D T hf ?_))
    (hS.gain_le_of_representation hb _)
  intro U hU V hV hl
  by_cases ha : V.V.data.a Y < (U.plus V).V.data.a Y
  · obtain ⟨hv, ht⟩ := hh U hU V ((he V).mpr hV) ha hl
    exact link_on_envelope hb (hf U hU) hv hl ht
  exact (((MovingField.right U V).equal_on (A := B) (le_of_not_gt ha)).1 _ hK).le

/-- For a possibly positive-dimensional optimum, an estimate at
one point suffices. The allowable error is the dimension gained
by the optimum on passing to its own arithmetic envelope. -/
theorem optimum_defined_of_horizontal_links (L D T : List W)
    (he : ∀ U, U ∈ L ↔ U ∈ D ++ T)
    (hY : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X)) {Z : Subvariety B.X}
    (hZ : Z ∈ optima (sum L).V.data.e (inside (Y : Set B.X))) (hx : x ∈ (Z : Set B.X))
    (hf : ∀ U ∈ D, SimpleMaximalAt (B := B) U z x)
    (hh : ∀ U ∈ D, ∀ V ∈ L, V.V.data.a Y < (U.plus V).V.data.a Y →
      (U.plus V).V.pointOrbitRank x < U.V.pointOrbitRank x + V.V.pointOrbitRank x →
      SimpleMaximalAt (B := B) V z x ∧ HorizontalLinkAt (B := B) U V x)
    (ht : (sum T).V.envelopeGain (B := B) hb (point x) ≤ sdim (hb.envelope Z) - sdim Z) :
    Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) := by
  by_contra hn
  have hl := ((sum L).V.optimum_point_gain (B := B) hb hY hZ hn hx).2
  rw [gain_eq_of_horizontal_links hb L D T he hY (hZ.1 hx) hf hh] at hl
  exact hl.not_ge ht

theorem optimal_point_algebraic_of_links (L D T : List W)
    (he : ∀ U, U ∈ L ↔ U ∈ D ++ T)
    (hY : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X))
    (hx : point x ∈ optima (sum L).V.data.e (inside (Y : Set B.X)))
    (hf : ∀ U ∈ D, SimpleMaximalAt (B := B) U z x)
    (hh : ∀ U ∈ D, ∀ V ∈ L, V.V.data.a Y < (U.plus V).V.data.a Y →
      (U.plus V).V.pointOrbitRank x < U.V.pointOrbitRank x + V.V.pointOrbitRank x →
      SimpleMaximalAt (B := B) V z x ∧ HorizontalLinkAt (B := B) U V x)
    (ht : (sum T).V.envelopeGain (B := B) hb (point x) ≤ sdim K) :
    B.M.AlgebraicPoint x := by
  apply (hb.singleton_iff_algebraicPoint x).mp
  apply optimum_defined_of_horizontal_links hb L D T he hY hx (mem_singleton x) hf hh
  simpa only [B.point_dim, sub_zero] using ht

include hb in
/-- With every factor maximal and every new pairwise dependence
covered, the residual list can be empty. No degree estimate is needed. -/
theorem optimal_point_algebraic_of_horizontal (L : List W)
    (hY : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X))
    (hx : point x ∈ optima (sum L).V.data.e (inside (Y : Set B.X)))
    (hf : ∀ U ∈ L, SimpleMaximalAt (B := B) U z x)
    (hh : ∀ U ∈ L, ∀ V ∈ L, V.V.data.a Y < (U.plus V).V.data.a Y →
      (U.plus V).V.pointOrbitRank x < U.V.pointOrbitRank x + V.V.pointOrbitRank x →
      HorizontalLinkAt (B := B) U V x) :
    B.M.AlgebraicPoint x := by
  apply optimal_point_algebraic_of_links hb L L [] (by simp) hY hx hf
    (fun U hU V hV ha hl => ⟨hf V hV, hh U hU V hV ha hl⟩)
  have he (Z : Subvariety B.X) : (empty B.M w).V.data.a Z = 0 := by
    obtain ⟨_, _, hr⟩ := ((empty B.M w).V.domain_isGreatest Z).1
    rw [← hr]
    exact Filtered.rank_eq_zero_of_le fun T _ => by
      rw [Subsingleton.elim (α := Mat 0) T 0]
      exact Submodule.zero_mem _
  change (empty B.M w).V.data.a K - (empty B.M w).V.data.a (point x) ≤ _
  rw [he, he, sub_self]
  exact Int.natCast_nonneg _

end
end ZilberPink.Coordinates.PairLoss
