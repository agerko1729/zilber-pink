import ZilberPink.GlobalCounts.Criterion
import ZilberPink.MovingPeriods.Comparison
import ZilberPink.MovingPeriods.Elliptic
import ZilberPink.MovingPeriods.Regularity
import ZilberPink.MovingPeriods.Sections
import ZilberPink.RationalPowerTraces

/-!
# Exact dimensions for a frozen comparison
-/

namespace ZilberPink.Coordinates
open WeightedVariation
noncomputable section

variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w) (u : B.X)
local notation "E" => whole B.X

theorem FrozenOne.stationary_dimension :
    (W.V.frozenPair u).data.a E - (W.V.frozenPair u).restrictedMonodromyRank E = W.V.pointOrbitRank u := by
  let J := W.V.frozenPair u
  have hm := J.stationary_rank_antitone (le_whole (point u))
  dsimp only at hm
  rw [J.domain_point,J.restricted_rank_zero (J.period_point u),sub_zero] at hm
  have h₀ := (W.freeze u).V.restricted_rank_zero (B:=B) (ShortPower.period_freeze (A:=B) W u E)
  have hb := (Variation.plus_monodromy_bounds (B:=B) (W.freeze u) W E).1
  rw [h₀,zero_add,Variation.moving_rank_whole (B:=B) W.V u] at hb
  change J.restrictedMonodromyRank E ≤ _ at hb
  have ht : J.data.a E = _ := W.V.frozenPair_moving_rank (B:=B) u
  have he : J.pointOrbitRank u = W.V.pointOrbitRank u := W.V.frozenPair_point u
  change J.data.a E - J.restrictedMonodromyRank E = _
  omega

theorem FrozenOne.defect_of_full (h : W.V.FullMonodromyLie B.smooth u) :
    (W.V.frozenPair u).data.e E = W.V.pointOrbitRank u + W.V.data.a E - sdim E := by
  obtain ⟨D⟩ := W.V.exists_monodromySplit_smooth B.smooth u
  rw [Variation.source_defect_sdim,W.V.frozenPair_moving_rank (B:=B),D.orbitRank_at u,h.moving_orbit D]

end
end ZilberPink.Coordinates

/-!
## Strict rank drop from moving dimensions on a square

The two pulled-back monodromy orbit dimensions can sum to
more than the joint dimension. This excess is preserved by
conjugation and bounds the increment in point orbit dimension
from adjoining the second fiber to the first.
-/

namespace ZilberPink.Coordinates.FrozenOne

open Set WeightedVariation ModelConjugation
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w)
local notation "E" => whole B.X
local notation "C" => B.product B
local notation "L" => WeightedVariation.pullback (B.M.regular_fst B.M) W
local notation "R" => WeightedVariation.pullback (B.M.regular_snd B.M) W
local notation "J" => W.externalPair (A := B) (B := B) W

def sharedRank (Z : Subvariety (B.product B).X) : ℤ :=
  (L).V.restrictedMonodromyRank (A := C) Z + (R).V.restrictedMonodromyRank (A := C) Z -
    (J).V.restrictedMonodromyRank (A := C) Z

def SharedMotion (u x : B.X) : Prop :=
  ∃ Z : Subvariety (B.product B).X, Secants.pair B u x ∈ (Z : Set (B.product B).X) ∧
    sdim E < sharedRank (B := B) W Z

/-- Neither projection has to be dominant. -/
theorem increment_le_of_shared_rank {u x : B.X} {Z : Subvariety (B.product B).X}
    (hz : Secants.pair B u x ∈ (Z : Set (B.product B).X)) :
    (W.V.frozenPair u).pointOrbitRank x - W.V.pointOrbitRank u ≤ W.V.data.a E - sharedRank (B := B) W Z := by
  let U : WeightedVariation (B.product B).M w := L
  let V : WeightedVariation (B.product B).M w := R
  let T := U.plus V
  let z := Secants.pair B u x
  have ht : point z ≤ Z := singleton_subset_iff.mpr hz
  have h := (MovingField.left U V).increment (B.product B).smooth ht
  rw [Variation.domain_point,Variation.domain_point] at h
  have hu : T.V.pointOrbitRank z = (W.V.frozenPair u).pointOrbitRank x := rfl
  have hv : U.V.pointOrbitRank z = W.V.pointOrbitRank u := rfl
  change T.V.pointOrbitRank z - U.V.pointOrbitRank z ≤ T.V.data.a Z - U.V.data.a Z at h
  rw [hu,hv] at h
  have hc := (Variation.plus_monodromy_bounds (B := C) U V Z).2
  change T.V.data.a Z - T.V.restrictedMonodromyRank Z ≤
    U.V.data.a Z - U.V.restrictedMonodromyRank Z + (V.V.data.a Z - V.V.restrictedMonodromyRank Z) at hc
  obtain ⟨v,_,he⟩ := (V.V.domain_isGreatest Z).1
  have hd : V.V.data.a Z ≤ W.V.data.a E := he.symm.trans_le ((W.V.domain_isGreatest E).2 ⟨v.snd,mem_univ _,rfl⟩)
  change _ ≤ _ - (U.V.restrictedMonodromyRank Z + V.V.restrictedMonodromyRank Z - T.V.restrictedMonodromyRank Z)
  omega

/-- A single set of coefficients works on the entire square. -/
theorem conjugate_motion :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (A : Action B σ) u x,
      SharedMotion (B := B) W u x → SharedMotion (B := B) W (A.e u) (A.e x) := by
  obtain ⟨S,hS⟩ := conjugate_dimensions (B := C) (J).V
  obtain ⟨T,hT⟩ := parameters_all fun b => parameters_map C B (Secants.regular_side B b)
  obtain ⟨P,hP⟩ := invariant_monodromy (B := C) (L).V
  obtain ⟨Q,hQ⟩ := invariant_monodromy (B := C) (R).V
  refine ⟨S ∪ T ∪ P ∪ Q, fun σ hσ A u x ⟨Z,hz,hr⟩ => ?_⟩
  obtain ⟨⟨D⟩,hD⟩ := hS σ (fun a ha => hσ a (by simp [ha]))
  have ht (b) := hT σ (fun a ha => hσ a (by simp [ha])) b D A
  have he : D.e (Secants.pair B u x) = Secants.pair B (A.e u) (A.e x) :=
    ProjectiveModel.Product.ext (ht true _) (ht false _)
  refine ⟨D.var Z,he ▸ (D.mem Z _).mpr hz,?_⟩
  unfold sharedRank
  rw [(hD D Z).1,hP σ (fun a ha => hσ a (by simp [ha])) D Z,
    hQ σ (fun a ha => hσ a (by simp [ha])) D Z]
  exact hr

/-- Fixing the first fiber as well, large shared moving rank
forces strict drop at every conjugate of the second point. -/
theorem conjugate_shared_motion (u : B.X) (h : W.V.FullMonodromyLie B.smooth u) :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ s, B.FieldAction σ s → ∀ x, SharedMotion (B := B) W u x →
      (W.V.frozenPair u).data.e (point (s x)) < (W.V.frozenPair u).data.e E := by
  obtain ⟨S,hS⟩ := conjugate_motion (B := B) W
  obtain ⟨T,hT⟩ := parameters_closed B (point u).isClosed
  refine ⟨S ∪ T,fun σ hσ s hs x hx => ?_⟩
  let A := Action.ofField hs
  have hu : A.e u = u := (hT σ (hσ.mono Finset.subset_union_right) A).le (mem_image_of_mem _ rfl)
  have hh := hS σ (hσ.mono Finset.subset_union_left) A u x hx
  rw [hu] at hh
  obtain ⟨Z,hz,hr⟩ := hh
  have ht := increment_le_of_shared_rank (B := B) W hz
  rw [Variation.source_defect_point,defect_of_full W u h]
  change (W.V.frozenPair u).pointOrbitRank (A.e x) < _
  omega

end
end ZilberPink.Coordinates.FrozenOne

/-!
## Arithmetic tests with an optimal frozen anchor

One field must transport strict defect drops from the indicated
starting points. The denominator estimate must also apply to their
conjugates, which need not satisfy the starting conditions.
-/

namespace ZilberPink.Coordinates.BKU
open Set RankSections ModelConjugation ConjugateCount FrozenOne Legendre.Factors
noncomputable section

variable {B : ModelObj} (W : WeightedVariation B.M 0) (u : B.X)
local notation "E" => whole B.X

/-- Both points are optimal in both frozen systems. The only
transport test is for pairs not explained by shared motion. -/
def transportPoints : Set B.X :=
  {x ∈ reciprocal (B:=B) W u | ¬SharedMotion (B:=B) W u x}

private theorem transport_reciprocal (hW : W.V.FullMonodromyLie B.smooth u)
    (h : TransportFrom (W.V.frozenPair u) E (transportPoints (B:=B) W u)) :
    TransportFrom (W.V.frozenPair u) E (reciprocal (B:=B) W u) := by
  obtain ⟨S,hS⟩ := h
  obtain ⟨T,hT⟩ := conjugate_shared_motion W u hW
  refine ⟨S ∪ T,fun σ hσ s hs x hx hy => ?_⟩
  by_cases ht : SharedMotion (B:=B) W u x
  · exact hT σ (fun c hc => hσ c (Finset.mem_union_right _ hc)) s hs x ht
  exact hS σ (fun c hc => hσ c (Finset.mem_union_left _ hc)) s hs x ⟨hx,ht⟩ hy

private theorem transport_subset {r : ℕ} {V : Variation B.M r} {X : Set B.X}
    (h : ConjugateDrop V E) (hx : X ⊆ optimalPoints V E) : TransportFrom V E X := by
  obtain ⟨S,hS⟩ := h
  exact ⟨S,fun σ ht s hs x hu => hS σ ht s hs x (hx hu)⟩

/-- A degree estimate in the interior rank range suffices after an
elliptic comparison. In the other cases we ask for the estimate
on all optimal points. A single fiber comparison with a filling system
removes the transport test entirely. -/
def AnchoredArithmetic : Prop :=
  ∀ (B : ModelObj) (W : WeightedVariation B.M 0) (u : B.X), ArithmeticSamples.Moving W u →
    let V := W.V.frozenPair u
    let Y := whole B.X
    u ∈ optimalPoints V Y →
    (ShortPower.MovingMatch (A:=B) (B:=line) V endStandard → V.InteriorEstimate Y) ∧
    (¬ ShortPower.MovingMatch (A:=B) (B:=line) V endStandard →
      DegreeEstimate V Y ∧ (LargeIdeal (B:=B) V u → ¬ RegularFactors (B:=B) V →
        ¬ FillingComparison (A:=B) W → TransportFrom V Y (transportPoints (B:=B) W u)))

theorem conjecture_iff_anchored_arithmetic : Conjecture ↔ AnchoredArithmetic := by
  constructor
  · intro h B W u hW V Y _
    have ht := zilberPink_iff_moving_generic_bound.mpr
      (analyticZilberPink_iff_moving.mp (conjecture_iff_analytic.mp h))
    have hV := (zilberPink_iff_numerical_nondensity.mp ht).finiteOptima B V
    have hd : 0 < sdim Y := hW.2.2.2.2.1
    have hp : V.data.p Y = sdim Y :=
      (congrFun (ShortPower.period_frozenPair (A:=B) W u) Y).trans (hW.2.2.2.2.2.2 Y)
    obtain ⟨hg,he⟩ := (finiteOptima_iff_conjugate_degree V).mp hV Y hd hp
    exact ⟨fun hm => (hm.elliptic_rigidity.1.degree_iff hd).mp he,
      fun _ => ⟨he,fun _ _ _ => transport_subset hg (fun _ hx => hx.1.1)⟩⟩
  intro h
  apply of_reciprocal_points
  intro B W u hW hu hi
  let V := W.V.frozenPair u
  let P := reciprocal (B:=B) W u
  have hs : P ⊆ optimalPoints V (whole B.X) := fun _ hx => hx.1
  have hd : 0 < sdim (whole B.X) := hW.2.2.2.2.1
  obtain ⟨he,ho⟩ := h B W u hW hu
  by_cases hm : ShortPower.MovingMatch (A:=B) (B:=line) V endStandard
  · obtain ⟨hr,hg⟩ := hm.elliptic_rigidity
    exact finite_from V hs (transport_subset (hg.drop hd) hs) ((hr.degree_iff hd).mpr (he hm)) hi
  obtain ⟨he,hg⟩ := ho hm
  refine finite_from V hs ?_ he hi
  by_cases hj : LargeIdeal (B:=B) V u
  · by_cases hp : RegularFactors (B:=B) V
    · exact transport_subset (hp.invariant.drop hd) hs
    by_cases hw : FillingComparison (A:=B) W
    · exact transport_subset ((hw.frozen_pair u).drop hd) hs
    exact transport_reciprocal W u hW.1 (hg hj hp hw)
  exact transport_subset ((invariant_of_no_large_ideal V u hj).drop hd) hs

end
end ZilberPink.Coordinates.BKU
