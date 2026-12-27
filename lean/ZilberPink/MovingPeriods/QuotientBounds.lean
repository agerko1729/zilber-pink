import ZilberPink.HodgeHeight.LinkBounds
import ZilberPink.MovingPeriods.PartnerBound
import ZilberPink.MovingPeriods.FiniteMatches
import ZilberPink.MovingPeriods.HorizontalGaps
import ZilberPink.MovingPeriods.MovingLinks

/-! # Joint projector cost through positive-period links -/

namespace ZilberPink.Coordinates.LinkCost

open Set WeightedVariation Dominant HorizontalDimension RationalAdvance
noncomputable section
variable {B : ModelObj} {w : ℤ} (U V : WeightedVariation B.M w) {z : B.X}
local notation "W" => WeightedVariation.V (U.plus V)
local notation "α" => U.V.data.a (whole B.X)

variable (hf : U.V.FullMonodromyLie B.smooth z)
  (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))

include hf hs in
theorem generic_increment {Z : Subvariety B.X} (hU : U.V.data.a Z = α)
    (h : (W).data.a Z < α + V.V.data.a Z) : (W).data.a Z = V.V.data.a Z := by
  obtain ⟨x,hx,hj⟩ := ((W).domain_isGreatest Z).1
  have hl := ((MovingField.left U V).max_of_max B.smooth hx hj).trans hU
  have hr := (MovingField.right U V).max_of_max B.smooth hx hj
  have he := PairLoss.simple_increment (B := B) U V hf hs hl
  omega

include hf hs in
theorem exists_weak_link {Z Y : Subvariety B.X} (hZY : Z ≤ Y) (ha : U.V.data.a Z = α)
    (hp : 0 < U.V.data.p Z) (hh : (W).data.a Z < α + V.V.data.a Z)
    (ht : ∀ T, Z ≤ T → T ≤ Y → sdim T - sdim Z < α + (V.V.data.a T - V.V.data.a Z)) :
    ∃ T ∈ optima (weakDefect (B := B) (W)) (inside (Y : Set B.X)), Z ≤ T ∧
      U.V.RestrictedFull (B := B) T ∧ (W).data.a T = V.V.data.a T := by
  have hr := generic_increment U V hf hs ha hh
  have hm := sdim_strictMono B.smooth.1
  obtain ⟨T,hT,hZT,he⟩ := exists_optimal_above sdim (W).data.e (inside (Y : Set B.X)) (sdim Y)
    (fun _ h => hm.monotone h) (fun _ _ _ _ h => hm h) hZY
  have hu : U.V.data.a T = α := le_antisymm (U.V.domain_mono (le_whole _))
    (ha.symm.le.trans (U.V.domain_mono hZT))
  have hgap := ht T hZT hT.1
  have hj : (W).data.a T = V.V.data.a T := by
    apply generic_increment U V hf hs hu
    rw [Variation.source_defect_sdim,Variation.source_defect_sdim,hr] at he
    omega
  have hfull := U.V.restrictedFull_of_simple hf hs hu (hp.trans_le (U.V.period_mono hZT))
  exact ⟨T,source_optima_subset_weak (B := B) (W) _ hT,hZT,hfull,hj⟩

include hf hs in
/-- The partner need not be simple, fully moving, or maximal on Z.
Both individual ranks may drop at the point. -/
theorem denominator_through_link (Y : Subvariety B.X) :
    ∃ C e : ℕ, ∀ Z ≤ Y, U.V.data.a Z = α → 0 < U.V.data.p Z →
      (W).data.a Z < α + V.V.data.a Z →
      (∀ T, Z ≤ T → T ≤ Y → sdim T - sdim Z < α + (V.V.data.a T - V.V.data.a Z)) →
      ∀ x ∈ (Z : Set B.X), lieDenominator (B := B) (W) (point x) ≤ C*(1+lieDenominator (B := B) V.V (point x))^e := by
  obtain ⟨C,e,hC⟩ := denominator_on_weak U V Y.isClosed
  refine ⟨C,e,fun Z hZY ha hp hh ht x hx => ?_⟩
  obtain ⟨T,hT,hZT,hfull,hj⟩ := exists_weak_link U V hf hs hZY ha hp hh ht
  apply hC T hT hfull x (hZT hx)
  have heq := ((MovingField.right U V).equal_on (A := B) hj.le).1
    (point x) (singleton_subset_iff.mpr (hZT hx))
  rw [Variation.domain_point,Variation.domain_point] at heq
  omega

include hf hs in
theorem denominator_through_codimension (Y : Subvariety B.X) :
    ∃ C e : ℕ, ∀ Z ≤ Y, U.V.data.a Z = α → 0 < U.V.data.p Z →
      (W).data.a Z < α + V.V.data.a Z → sdim Y - sdim Z < α →
      ∀ x ∈ (Z : Set B.X), lieDenominator (B := B) (W) (point x) ≤ C*(1+lieDenominator (B := B) V.V (point x))^e := by
  obtain ⟨C,e,h⟩ := denominator_through_link U V hf hs Y
  refine ⟨C,e,fun Z hZ ha hp hl hc => h Z hZ ha hp hl (fun T hZT hTY => ?_)⟩
  have := (sdim_strictMono B.smooth.1).monotone hTY
  have := V.V.domain_mono hZT
  omega

end
end ZilberPink.Coordinates.LinkCost

/-!
## Horizontal bounds with just one maximal projection

The first period must move along the witness. For the second
system no simplicity or generic rank assumption is needed.
-/

namespace ZilberPink.Coordinates.LinkCost

open Set HorizontalDimension WeightedVariation Dominant OrbitLoss JointCentralizer RationalAdvance
open private horizontal_bounds from ZilberPink.MovingPeriods.Horizontal
open private generic_horizontal_sum from ZilberPink.MovingPeriods.HorizontalGaps
noncomputable section
variable {B : ModelObj} {w : ℤ} (U V : WeightedVariation B.M w) {z : B.X}
local notation "J" => Variation.directSum U.V V.V (U.weight.trans V.weight.symm)
local notation "W" => WeightedVariation.V (U.plus V)
local notation "α" => U.V.data.a (whole B.X)
local notation "β" => V.V.data.a (whole B.X)
local notation "h₁" => genericHorizontalRank (B := B) U.V
local notation "h₂" => genericHorizontalRank (B := B) V.V

theorem special_codim {Z : Subvariety B.X} (hZ : Z ∈ (W).data.special)
    (hu : U.V.data.a Z = α) :
    sdim (whole B.X) - sdim Z ≤ min h₂ (h₁ + (β - V.V.data.a Z)) := by
  obtain ⟨x,hx,hj,hd⟩ := codimension_of_special (B := B) (J) hZ
  have hm := ((MovingField.left U V).max_of_max B.smooth hx hj.2.1).trans hu
  have hr := (MovingField.right U V).max_of_max B.smooth hx hj.2.1
  let H := (J).pointLieSpace x
  have hb : Blocks H := fun _ ht => U.V.directSum_lie_block V.V (U.weight.trans V.weight.symm) x ht
  have ha := (J).grade_mem_markedLie ((J).covers x)
  obtain ⟨hp,hq,_⟩ := horizontal_bounds U.V V.V (U.weight.trans V.weight.symm) x hb
    (fun _ hy => ((J).markedGroup_rational ((J).covers x)).commutator_mem_lie ha hy)
  obtain ⟨_,_,hl,_⟩ := (PairGain.left_chart U V x).projection rfl
  obtain ⟨_,_,hr',_⟩ := (PairGain.right_chart U V x).projection (U.weight.trans V.weight.symm)
  change H.map (HodgeSum.projLeft U.r V.r).l = U.V.pointLieSpace x at hl
  change H.map (HodgeSum.projRight U.r V.r).l = V.V.pointLieSpace x at hr'
  rw [hl] at hp
  rw [hr'] at hq
  have ht := generic_horizontal_sum U.V V.V (U.weight.trans V.weight.symm) x
  have he := horizontal_eq_generic U.V hm
  have hv := horizontal_drop_le V.V x
  rw [hr] at hv
  unfold pointHorizontalRank at he hv
  unfold H at hp hq
  omega

variable (hf : U.V.FullMonodromyLie B.smooth z)
  (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))

include hf hs in
theorem weak_of_horizontal {Z : Subvariety B.X} (ha : U.V.data.a Z = α) (hp : 0 < U.V.data.p Z)
    (hl : (W).data.a Z < α + V.V.data.a Z) (hh : min h₂ (h₁ + (β - V.V.data.a Z)) < α) :
    ∃ T ∈ optima (weakDefect (B := B) (W)) (inside (whole B.X : Set B.X)), Z ≤ T ∧
      U.V.RestrictedFull (B := B) T ∧ (W).data.a T = V.V.data.a T := by
  obtain ⟨T,hT,hZT,hg⟩ := (W).exists_special_above B.smooth.1 Z
  have he := (W).domain_eq_smooth B.smooth hZT hg.symm
  have hu := U.V.domain_mono hZT
  have hv := V.V.domain_mono hZT
  have hle := U.V.domain_mono (le_whole T)
  have ha' : U.V.data.a T = α := by omega
  have hd := special_codim U V hT ha'
  obtain ⟨S,hS,hTS,hfull,heq⟩ := exists_weak_link U V hf hs (le_whole T) ha'
    (hp.trans_le (U.V.period_mono hZT)) (by omega) (fun Y hTY hY => by
      have := (sdim_strictMono B.smooth.1).monotone hY
      have := V.V.domain_mono hTY
      omega)
  exact ⟨S,hS,hZT.trans hTS,hfull,heq⟩

include hf hs in
theorem denominator_through_horizontal :
    ∃ C e : ℕ, ∀ Z : Subvariety B.X, U.V.data.a Z = α → 0 < U.V.data.p Z →
      (W).data.a Z < α + V.V.data.a Z → min h₂ (h₁ + (β - V.V.data.a Z)) < α →
      ∀ x ∈ (Z : Set B.X), lieDenominator (B := B) (W) (point x) ≤ C*(1+lieDenominator (B := B) V.V (point x))^e := by
  obtain ⟨C,e,h⟩ := denominator_on_weak U V (whole B.X).isClosed
  refine ⟨C,e,fun Z ha hp hl hh x hx => ?_⟩
  obtain ⟨T,hT,hZT,hu,he⟩ := weak_of_horizontal U V hf hs ha hp hl hh
  apply h T hT hu x (hZT hx)
  have hi := ((MovingField.right U V).equal_on (A := B) he.le).1 (point x) (singleton_subset_iff.mpr (hZT hx))
  rw [Variation.domain_point,Variation.domain_point] at hi
  omega

end
end ZilberPink.Coordinates.LinkCost

/-!
## Polynomial cost of a moving quotient

The horizontal gap controls the codimension of a containing
weak optimum. The estimate for the specializations needs
neither simple monodromy nor ambient maximality of the
second system.
-/

namespace ZilberPink.Coordinates.WeightedVariation

open Set HorizontalDimension OrbitLoss Dominant RationalAdvance
open private horizontal_surjective from ZilberPink.MovingPeriods.HorizontalGaps
noncomputable section
variable {A B : ModelObj} {w : ℤ} (U : WeightedVariation A.M w) (V : WeightedVariation B.M w)
variable {z : A.X}
local notation "C" => A.product B
local notation "E" => whole (ModelObj.X (A.product B))
local notation "J" => WeightedVariation.V (U.externalPair (A := A) (B := B) V)
local notation "α" => U.V.data.a (whole A.X)
local notation "β" => V.V.data.a (whole B.X)
local notation "h₁" => genericHorizontalRank (B := A) U.V
local notation "h₂" => genericHorizontalRank (B := B) V.V
local notation "L" => pullback (A.M.regular_fst B.M) U
local notation "R" => pullback (A.M.regular_snd B.M) V

variable (hf : U.V.FullMonodromyLie A.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))

include hf hs in
theorem weak_of_quotient {Z : Subvariety (A.product B).X}
    (hm : MovingQuotient (B := C) (L) (R) Z) (hh : min h₂ (h₁ + (β - (R).V.data.a Z)) < α) :
    ∃ T ∈ optima (weakDefect (B := C) (J)) (inside (E : Set (C).X)), Z ≤ T ∧
      (L).V.RestrictedFull (B := C) T ∧ (J).data.a T = (R).V.data.a T := by
  let t := Classical.arbitrary B.X
  let p : (C).X := ⟨z,t⟩
  let f := A.M.regular_fst B.M
  let g := A.M.regular_snd B.M
  have hf' : Function.Surjective (fun b : (C).X => b.fst) := fun x => ⟨⟨x,t⟩,rfl⟩
  have hg' : Function.Surjective (fun b : (C).X => b.snd) := fun y => ⟨⟨z,y⟩,rfl⟩
  let T : WeightedVariation (C).M w := L
  let S : WeightedVariation (C).M w := R
  have hF : T.V.FullMonodromyLie (C).smooth p :=
    (U.V.pullback_fullMonodromyLie_iff_of_dense (A := C) (B := A) f hf'.denseRange p).mpr hf
  have hS : NoProperRationalIdeal (lieSpace (T.V.rational_algebraicMonodromy p)) :=
    (congrArg NoProperRationalIdeal
      (U.V.pullback_monodromy_lie_of_dense (A := C) (B := A) f hf'.denseRange p)).mpr hs

  have hl : T.V.data.a E = α :=
    (U.V.pullback_ranks f A.smooth E).2.trans (congrArg U.V.data.a (f.imageClosure_whole hf'.denseRange))
  have hr : S.V.data.a E = β :=
    (V.V.pullback_ranks g B.smooth E).2.trans (congrArg V.V.data.a (g.imageClosure_whole hg'.denseRange))
  have hL : genericHorizontalRank (B := C) T.V = h₁ := horizontal_surjective (A := C) (B := A) U f hf'
  have hR : genericHorizontalRank (B := C) S.V = h₂ := horizontal_surjective (A := C) (B := B) V g hg'

  change MovingQuotient (B := C) T S Z at hm
  have ha : T.V.data.a Z = T.V.data.a E := le_antisymm (T.V.domain_mono (le_whole _))
    (hm.left.symm.le.trans (T.V.restrictedMonodromyRank_bounds (A := C) Z).2)
  have hc : min (genericHorizontalRank (B := C) S.V)
      (genericHorizontalRank (B := C) T.V + (S.V.data.a E-S.V.data.a Z)) < T.V.data.a E := by
    rw [hl,hr,hL,hR]
    exact hh
  have hpos : 0 < T.V.data.a E := by
    have hn (U : WeightedVariation (C).M w) : 0 ≤ genericHorizontalRank (B := C) U.V :=
      Filtered.rank_nonneg _ _
    have := S.V.domain_mono (le_whole Z)
    have := hn T
    have := hn S
    omega
  have hp : 0 < T.V.data.p Z := lt_of_le_of_ne (Int.natCast_nonneg _) fun ht =>
    hpos.ne' (hm.left.symm.trans (T.V.restricted_rank_zero (B := C) ht.symm))
  have hj : (T.plus S).V.data.a Z < T.V.data.a E + S.V.data.a Z := by rw [hm.orbit];omega
  exact LinkCost.weak_of_horizontal (B := C) T S hF hS ha hp hj hc

include hf hs in
theorem denominator_on_quotients :
    ∃ D e : ℕ, ∀ Z : Subvariety (A.product B).X, MovingQuotient (B := C) (L) (R) Z →
      min h₂ (h₁ + (β - (R).V.data.a Z)) < α →
      ∀ b ∈ (Z : Set (C).X), lieDenominator (B := C) (J) (point b) ≤
        D * (1 + lieDenominator (B := B) V.V (point b.snd))^e := by
  let S : WeightedVariation (C).M w := R
  obtain ⟨D,e,hD⟩ := LinkCost.denominator_on_weak (B := C) (L) S (E).isClosed
  refine ⟨D,e,fun Z hm hh b hb => ?_⟩
  obtain ⟨T,hT,hZT,hu,he⟩ := weak_of_quotient U V hf hs hm hh
  have hi : (J).pointOrbitRank b - (R).V.pointOrbitRank b = (J).data.a T - (R).V.data.a T := by
    have ht : (J).pointOrbitRank b = (R).V.pointOrbitRank b := hm.point hb
    rw [ht,he,sub_self,sub_self]
  have hc' := hD T hT hu b (hZT hb) hi
  have heq : lieDenominator (B := C) S.V (point b) = lieDenominator (B := B) V.V (point b.snd) :=
    (point_least (B := C) S.V b (V.V.gradingProjector b.snd)).unique
      (point_least (B := B) V.V b.snd (V.V.gradingProjector b.snd))
  rw [heq] at hc'
  exact hc'

include hf hs in
theorem denominator_of_movingLink :
    ∃ D e : ℕ, ∀ x : A.X, ∀ y : B.X, U.MovingLink (A := A) (B := B) V x y →
      min h₂ (h₁ + (β - V.V.pointOrbitRank y)) < α →
      lieDenominator (B := C) (J) (point ⟨x,y⟩) ≤ D * (1 + lieDenominator (B := B) V.V (point y))^e := by
  obtain ⟨D,e,h⟩ := denominator_on_quotients U V hf hs
  refine ⟨D,e,fun x y ⟨Z,hz,hm⟩ hh => ?_⟩
  have hd : V.V.pointOrbitRank y ≤ (R).V.data.a Z := ((R).V.domain_isGreatest Z).2 ⟨_,hz,rfl⟩
  exact h Z hm (by omega) ⟨x,y⟩ hz

theorem pair_denominator_of_movingLink (U V : WeightedVariation B.M w) {t : B.X}
    (hf : U.V.FullMonodromyLie B.smooth t)
    (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy t))) :
    ∃ D e : ℕ, ∀ x : B.X, U.MovingLink (A := B) (B := B) V x x →
      min (genericHorizontalRank (B := B) V.V)
        (genericHorizontalRank (B := B) U.V + (V.V.data.a (whole B.X) - V.V.pointOrbitRank x)) <
          U.V.data.a (whole B.X) →
      lieDenominator (B := B) (U.plus V).V (point x) ≤ D * (1 + lieDenominator (B := B) V.V (point x))^e := by
  obtain ⟨D,e,h⟩ := U.denominator_of_movingLink (A := B) (B := B) V hf hs
  refine ⟨D,e,fun x hm hh => ?_⟩
  let W := (U.externalPair (A := B) (B := B) V).V
  let Q := (U.plus V).V.gradingProjector x
  exact ((point_least (B := B) (U.plus V).V x Q).unique
    (point_least (B := B.product B) W ⟨x,x⟩ Q)).le.trans (h x x hm hh)

end
end ZilberPink.Coordinates.WeightedVariation
