import ZilberPink.MovingPeriods.FiniteMatches
import ZilberPink.MovingPeriods.HorizontalMatches

/-!
# Optimal partners of a fixed Hodge structure

Allow different source and partner variations. On any input, an
optimal partner gives a lower bound for the codimension of every
contracted ambient subvariety through it. This includes points
where the period differential drops rank.
-/

namespace ZilberPink.Coordinates.Variation
open Set RankSections
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

theorem periodCodimAt_of_optimal {Y : Subvariety B.X} {x : B.X} (hx : x ∈ optimalPoints V Y) :
    V.PeriodCodimAt (B := B) x (sdim Y) := by
  letI := B.M.noetherian
  intro Z hz hr
  obtain ⟨T, hT, ht⟩ := exists_maximal_inside (Y.isClosed.inter Z.isClosed)
    (show point x ∈ inside _ from singleton_subset_iff.mpr ⟨hx.1 rfl, hz⟩)
  have hd := B.dim_inter_component hT
  have ho := relative_of_optimal (show x ∈ optimalPoints V T from
    optimal_restrict hx ht (hT.1.trans inter_subset_left))
  have hi := CodimensionTest.relative_fiber V ho.1 ho.2
  rw [B.point_dim, V.period_point] at hi
  have hp := V.period_mono (show T ≤ Z from hT.1.trans inter_subset_right)
  omega

end
end ZilberPink.Coordinates.Variation

namespace ZilberPink.Coordinates.FrozenOne
open Set RankSections WeightedVariation OrbitLoss RationalAdvance Dominant ConjugateCount
noncomputable section
variable {A B : ModelObj} {w : ℤ} (U : WeightedVariation A.M w) (V : WeightedVariation B.M w)
local notation "E" => whole B.X
local notation "α" => U.V.data.a (whole A.X)
local notation "β" => V.V.data.a E
local notation "J" => WeightedVariation.V (U.externalPair (A := A) (B := B) V)

/-- Hold the first fiber fixed and vary the partner. -/
def partnerSystem (s : A.X) : WeightedVariation B.M w :=
  (pullback (B.M.regular_const A.M s) U).plus V

theorem partner_point (s : A.X) (x : B.X) :
    lieDenominator (B := A.product B) (J) (point ⟨s, x⟩) =
      lieDenominator (B := B) (partnerSystem U V s).V (point x) := by
  let Q := (partnerSystem U V s).V.gradingProjector x
  exact (point_least (B := A.product B) (J) ⟨s, x⟩ Q).unique
    (point_least (B := B) (partnerSystem U V s).V x Q)

theorem partner_period (s : A.X) (Y : Subvariety B.X) :
    (partnerSystem U V s).V.data.p Y = V.V.data.p Y := by
  let T := pullback (B.M.regular_const A.M s) U
  have ht : T.V.data.p E = 0 := by
    have hi : (B.M.regular_const A.M s).imageClosure E ≤ point s :=
      closure_minimal (by rintro _ ⟨x, _, rfl⟩; rfl) (point s).isClosed
    have hp := U.V.pullback_period (B.M.regular_const A.M s) A.smooth E
    exact le_antisymm (hp.le.trans ((U.V.period_mono hi).trans_eq (U.V.period_point s))) (Int.natCast_nonneg _)
  exact congrFun (ShortPower.period_fixed_plus (A := B) V T ht) Y

private theorem partner_lt {s : A.X} {x : B.X} {Y : Subvariety B.X} (hd : 0 < sdim Y)
    (hx : x ∈ optimalPoints (partnerSystem U V s).V Y) (hy : V.V.pointOrbitRank x = β) :
    (J).pointOrbitRank ⟨s, x⟩ < U.V.pointOrbitRank s + V.V.pointOrbitRank x := by
  let T := pullback (B.M.regular_const A.M s) U
  have hi := hx.2 Y Subset.rfl (lt_of_le_of_ne hx.1 (ne_of_apply_ne sdim ((B.point_dim x).trans_lt hd).ne))
  rw [Variation.source_defect_point, Variation.source_defect_sdim] at hi
  have hk : (partnerSystem U V s).V.data.a Y ≤ T.V.data.a Y + V.V.data.a Y :=
    T.V.directSum_domain_le V.V (T.weight.trans V.weight.symm) Y
  obtain ⟨y, _, hr⟩ := (T.V.domain_isGreatest Y).1
  change U.V.pointOrbitRank s = T.V.data.a Y at hr
  change (partnerSystem U V s).V.pointOrbitRank x < _
  have h := V.V.domain_mono (le_whole Y)
  omega

/-- The bound is uniform in the two fibers and the closed input.
The second variation may have a stationary part. -/
theorem partner_denominator {z : A.X} {t : B.X}
    (hf : U.V.FullMonodromyLie A.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))
    (ht : NoProperRationalIdeal (lieSpace (V.V.rational_algebraicMonodromy t))) :
    ∃ N : ℕ, ∀ (s : A.X) (Y : Subvariety B.X) (x : B.X) {p : ℤ}, 0 < sdim Y →
      x ∈ optimalPoints (partnerSystem U V s).V Y →
      U.V.pointOrbitRank s = α → V.V.pointOrbitRank x = β → U.V.pointOrbitRank s = V.V.pointOrbitRank x →
      U.V.PeriodCodimAt (B := A) s p →
      min (pointHorizontalRank (B := A) U.V s) (pointHorizontalRank (B := B) V.V x) < p + sdim Y →
      min (pointHorizontalRank (B := A) U.V s) (pointHorizontalRank (B := B) V.V x) < α →
      lieDenominator (B := B) (partnerSystem U V s).V (point x) ≤ N := by
  obtain ⟨_, N, _, _, hN⟩ := external_cover U V hf hs ht
  refine ⟨N, ?_⟩
  intro s Y x p hd hx ha hb he hp hh hk
  have hl := partner_lt U V hd hx hb
  have hm := PairLoss.simple_increment U (pullback (A.M.regular_const B.M x) V) hf hs ha
  change (J).pointOrbitRank ⟨s, x⟩ - V.V.pointOrbitRank x = 0 ∨
    (J).pointOrbitRank ⟨s, x⟩ - V.V.pointOrbitRank x = α at hm
  have hmatch : U.OrbitMatch (A := A) (B := B) V s x := by
    change (J).pointOrbitRank ⟨s, x⟩ = V.V.pointOrbitRank x
    omega
  have hq : V.V.PeriodCodimAt (B := B) x (sdim Y) := fun Z hz h =>
    (partnerSystem U V s).V.periodCodimAt_of_optimal hx Z hz ((partner_period U V s Z).trans h)
  obtain ⟨Z, hZ, _, _, hr, h₁, h₂⟩ := exists_moving_match U V ha hb he hmatch hp hq hh
  have h' : (J).data.a Z < α + β := by
    change (J).pointOrbitRank ⟨s, x⟩ = V.V.pointOrbitRank x at hmatch
    omega
  rw [← partner_point U V s x]
  exact (hN s x Z ha hb hZ h₁ h₂ h' (.inl hk)).2.2

end
end ZilberPink.Coordinates.FrozenOne

/-! ## Degree estimates after adjoining a prescribed fiber -/

namespace ZilberPink.Coordinates.FrozenOne
open Set RankSections WeightedVariation OrbitLoss RationalAdvance Dominant ConjugateCount
noncomputable section

variable {A B : ModelObj} {w : ℤ} (U : WeightedVariation A.M w) (V : WeightedVariation B.M w)
    (s : A.X) {Y : Subvariety B.X}
local notation "E" => whole B.X
local notation "α" => U.V.data.a (whole A.X)
local notation "β" => V.V.data.a E
local notation "J" => WeightedVariation.V (partnerSystem (A := A) (B := B) U V s)

private theorem partner_contains :
    optimalPoints V.V Y ⊆ optimalPoints (J) Y :=
  fun _ hx => (MovingField.right (pullback (B.M.regular_const A.M s) U) V).optima_subset B.smooth _ hx

theorem degree_of_partner (hf : U.V.FullMonodromyLie A.smooth s)
    (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy s)))
    (ha : U.V.pointOrbitRank s = α) (hy : V.V.data.a Y ≤ α) (hd : 0 < sdim Y)
    (he : DegreeEstimate (J) Y) : DegreeEstimate V.V Y := by
  intro S
  obtain ⟨C, k, hC⟩ := he S
  refine ⟨C, k, fun x hx j hj ho => ?_⟩
  have hp := partner_contains U V s hx
  have h := hx.2 Y Subset.rfl (lt_of_le_of_ne hx.1 (ne_of_apply_ne sdim ((B.point_dim x).trans_lt hd).ne))
  rw [Variation.source_defect_point, Variation.source_defect_sdim] at h
  have hr : V.V.pointOrbitRank x < U.V.pointOrbitRank s := by omega
  exact (smaller_partner V x U s hf hs ha hp hr).2.1.trans (hC x hp j hj ho)

private theorem finite_extra {r : ℕ} (K : Variation B.M r) {D : Set B.X} {N : ℕ}
    (h : ∀ x ∈ optimalPoints K Y, x ∉ D → lieDenominator (B := B) K (point x) ≤ N) :
    (optimalPoints K Y \ D).Finite := by
  have hi : Function.Injective (fun x : B.X => point x) := fun _ _ eq =>
    singleton_injective (congrArg (fun Z : Subvariety B.X => (Z : Set B.X)) eq)
  exact ((finite_optima_denominator K Y.isClosed N).preimage hi.injOn).subset
    (fun x hx => ⟨hx.1, h x hx.1 hx.2⟩)

/-- On a positive-dimensional input, the displayed inequalities guarantee
that adjoining a specified fiber creates only finitely many new optimal
points. The degree estimate passes in both directions with the same
exponent. Neither smoothness of the input nor an open choice of anchor
is required. -/
theorem transfer_horizontal {t : B.X} (hf : U.V.FullMonodromyLie A.smooth s)
    (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy s)))
    (ht : NoProperRationalIdeal (lieSpace (V.V.rational_algebraicMonodromy t)))
    (ha : U.V.pointOrbitRank s = α) (he : β ≤ α) (hd : 0 < sdim Y)
    {p : ℤ} (hp : U.V.PeriodCodimAt (B := A) s p)
    (hh : pointHorizontalRank (B := A) U.V s < p + sdim Y)
    (hk : pointHorizontalRank (B := A) U.V s < α) :
    (optimalPoints (J) Y \ optimalPoints V.V Y).Finite ∧
      ((optimalPoints (J) Y).Finite ↔ (optimalPoints V.V Y).Finite) ∧
      (DegreeEstimate (J) Y ↔ DegreeEstimate V.V Y) := by
  obtain ⟨N, hN⟩ := partner_denominator U V hf hs ht
  have low {x : B.X} (hx : x ∈ optimalPoints (J) Y) (hl : V.V.pointOrbitRank x < U.V.pointOrbitRank s) :=
    smaller_partner V x U s hf hs ha hx hl
  have high {x : B.X} (hx : x ∈ optimalPoints (J) Y) (hl : ¬ V.V.pointOrbitRank x < U.V.pointOrbitRank s) :
      lieDenominator (B := B) (J) (point x) ≤ N := by
    have h := (V.V.domain_isGreatest E).2 ⟨x, mem_univ _, rfl⟩
    exact hN s Y x hd hx ha (by omega) (by omega) hp
      ((min_le_left ..).trans_lt hh) ((min_le_left ..).trans_lt hk)
  have hfin : (optimalPoints (J) Y \ optimalPoints V.V Y).Finite :=
    finite_extra (J) (N := N) fun x hx h => high hx fun hl => h (low hx hl).1
  have hs' := partner_contains (Y := Y) U V s
  refine ⟨hfin, ⟨fun h => h.subset hs', fun h => ?_⟩,
    degree_of_partner U V s hf hs ha ((V.V.domain_mono (le_whole Y)).trans he) hd, ?_⟩
  · refine (hfin.union h).subset fun x hx => ?_
    by_cases ho : x ∈ optimalPoints V.V Y
    · exact .inr ho
    exact .inl ⟨hx, ho⟩
  intro h S
  obtain ⟨C, k, hC⟩ := h S
  let D := lieDenominator (B := A) U.V (point s)
  refine ⟨max (D * C) N, k, fun x hx j hj ho => ?_⟩
  by_cases hl : V.V.pointOrbitRank x < U.V.pointOrbitRank s
  · obtain ⟨ho', _, h'⟩ := low hx hl
    refine h'.trans ((Nat.mul_le_mul_left D (hC x ho' j hj ho)).trans ?_)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (le_max_left ..)
  exact ((high hx hl).trans (le_max_right ..)).trans (Nat.le_mul_of_pos_right _ (by positivity))

end
end ZilberPink.Coordinates.FrozenOne

/-!
## An arbitrary stationary contribution

For an arbitrary fixed summand, optimum points may have no
individual rank drop on the moving part. We prove finiteness
of such points under the two horizontal inequalities.
-/

namespace ZilberPink.Coordinates.FrozenOne
open Set RankSections WeightedVariation OrbitLoss
noncomputable section
variable {B : ModelObj} {w : ℤ} (W C : WeightedVariation B.M w) {z : B.X}
local notation "a" => W.V.data.a (whole B.X)

/-- Only the moving summand is subject to a simplicity test. The
closed input and the stationary summand can be chosen arbitrarily. -/
theorem finite_stationary_maximal (hf : W.V.FullMonodromyLie B.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (W.V.rational_algebraicMonodromy z)))
    (hc : C.V.data.p (whole B.X) = 0) (Y : Subvariety B.X) :
    {x ∈ optimalPoints (W.plus C).V Y | W.V.pointOrbitRank x = a ∧
      pointHorizontalRank (B := B) W.V x < min a (2 * sdim Y)}.Finite := by
  let S := {x ∈ optimalPoints (W.plus C).V Y | W.V.pointOrbitRank x = a ∧
    pointHorizontalRank (B := B) W.V x < min a (2 * sdim Y)}
  obtain ⟨F, hF, hfin, hcover⟩ := exists_finite_samples W C hc S
  have h₁ : ∀ x ∈ S, 0 < sdim Y := by
    intro x hx
    have hh := (lt_min_iff.mp hx.2.2).2
    have hi : 0 ≤ pointHorizontalRank (B := B) W.V x := Filtered.rank_nonneg _ _
    omega
  have h₂ (u : B.X) (hu : u ∈ F) :
      (optimalPoints (W.V.frozenPair u) Y \ optimalPoints W.V Y).Finite := by
    have hu' := hF hu
    have hr : W.V.PeriodCodimAt (B := B) u (sdim Y) := fun Z hz he =>
      (W.plus C).V.periodCodimAt_of_optimal hu'.1 Z hz
        ((congrFun (ShortPower.period_plus_fixed (A := B) W C hc) Z).trans he)
    obtain ⟨hk, hh⟩ := lt_min_iff.mp hu'.2.2
    rw [two_mul] at hh
    exact (transfer_horizontal W W u (hf.at_point u) (W.V.noProperRationalIdeal_at hs u)
      hs hu'.2.1 le_rfl (h₁ u hu') hr hh hk).1
  refine (hfin.biUnion h₂).subset fun x hx => ?_
  obtain ⟨u, hu, hx'⟩ := hcover (inside (Y : Set B.X)) (point x) hx.1 ⟨x, rfl, hx⟩
  refine mem_iUnion₂.mpr ⟨u, hu, hx', fun hm => ?_⟩
  have hd := h₁ x hx
  have h := hm.2 Y Subset.rfl (lt_of_le_of_ne hm.1 (ne_of_apply_ne sdim ((B.point_dim x).trans_lt hd).ne))
  rw [Variation.source_defect_point, Variation.source_defect_sdim, hx.2.1] at h
  have := W.V.domain_mono (le_whole Y)
  omega

end
end ZilberPink.Coordinates.FrozenOne

namespace ZilberPink.Coordinates.Variation.MonodromySplit
open RankSections OrbitLoss
noncomputable section
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X} (D : V.MonodromySplit B.smooth z)

/-- The variation can have any weight and need not have full
monodromy. All dimension conditions concern its moving adjoint. -/
theorem finite_maximal_moving_points
    (hs : NoProperRationalIdeal (lieSpace (V.rational_algebraicMonodromy z))) (Y : Subvariety B.X) :
    let W := D.moving.variation
    {x ∈ optimalPoints V Y | W.pointOrbitRank x = W.data.a (whole B.X) ∧
      pointHorizontalRank (B := B) W x < min (W.data.a (whole B.X)) (2 * sdim Y)}.Finite := by
  intro W
  have he : D.joint.V.data.e = V.data.e := by
    funext T
    rw [source_defect_sdim, source_defect_sdim, D.orbit]
  have ho : optimalPoints D.joint.V Y = optimalPoints V Y := by
    unfold optimalPoints
    rw [he]
  rw [← ho]
  exact FrozenOne.finite_stationary_maximal D.moving.weighted D.fixed.weighted D.fullLie (D.moving_simple hs) D.zero Y

end
end ZilberPink.Coordinates.Variation.MonodromySplit
