import ZilberPink.MovingPeriods.FiniteMatches
import ZilberPink.MovingPeriods.HorizontalAnchors

/-!
# Shared motion implies joint rank loss

On the square, any positive shared monodromy rank forces both
projected period images to move. For a fully moving rationally
simple system, one endpoint of maximal rank then suffices to
identify all three orbit dimensions.
-/

namespace ZilberPink.Coordinates.FrozenOne
open Set RankSections WeightedVariation ModelConjugation OrbitLoss RationalAdvance Dominant
noncomputable section

variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w) {z : B.X}
    (hf : W.V.FullMonodromyLie B.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (W.V.rational_algebraicMonodromy z)))
local notation "E" => whole B.X
local notation "a" => W.V.data.a E
local notation "C" => B.product B
local notation "J" => WeightedVariation.V (W.externalPair (A := B) (B := B) W)
local notation "L" => WeightedVariation.pullback (B.M.regular_fst B.M) W
local notation "R" => WeightedVariation.pullback (B.M.regular_snd B.M) W

def bothPeriods (Z : Subvariety (B.product B).X) : Prop :=
  ∀ b, 0 < (W.V.pullback (Secants.regular_side B b)).data.p Z

theorem bothPeriods_of_shared {Z : Subvariety (B.product B).X} (h : 0 < sharedRank (B := B) W Z) :
    bothPeriods (B := B) W Z := by
  have hl := (MovingField.left (L) (R)).restricted_monodromy_le (B := C) Z
  have hr := (MovingField.right (L) (R)).restricted_monodromy_le (B := C) Z
  change (L).V.restrictedMonodromyRank (A := C) Z ≤ (J).restrictedMonodromyRank (A := C) Z at hl
  change (R).V.restrictedMonodromyRank (A := C) Z ≤ (J).restrictedMonodromyRank (A := C) Z at hr
  unfold sharedRank at h
  have pos (U : WeightedVariation (C).M w) (hh : 0 < U.V.restrictedMonodromyRank (A := C) Z) :
      0 < U.V.data.p Z := lt_of_le_of_ne (Int.natCast_nonneg _) fun he =>
    hh.ne' (U.V.restricted_rank_zero (B := C) he.symm)
  intro b
  cases b
  · exact pos (R) (by omega)
  exact pos (L) (by omega)

include hf in
theorem proper_of_shared {Z : Subvariety (B.product B).X} (h : 0 < sharedRank (B := B) W Z) :
    (J).data.a Z < (J).data.a (whole (C).X) := by
  have ha (b) : (W.V.pullback (Secants.regular_side B b)).data.a Z ≤ a := by
    rw [(W.V.pullback_ranks _ B.smooth _).2]
    exact W.V.domain_mono (le_whole _)
  have hl : (L).V.data.a Z ≤ a := ha true
  have hr : (R).V.data.a Z ≤ a := ha false
  have ht := (Variation.plus_monodromy_bounds (B := C) (L) (R) Z).2
  change (J).data.a Z - (J).restrictedMonodromyRank (A := C) Z ≤
    (L).V.data.a Z - (L).V.restrictedMonodromyRank (A := C) Z +
    ((R).V.data.a Z - (R).V.restrictedMonodromyRank (A := C) Z) at ht
  unfold sharedRank at h
  rw [external_additive W W hf]
  omega

include hf hs in
/-- Any positive shared motion links both point groups, provided
one endpoint has maximal individual orbit dimension. -/
theorem maximal_of_shared {u x : B.X} {Z : Subvariety (B.product B).X}
    (hz : Secants.pair B u x ∈ (Z : Set (B.product B).X)) (h : 0 < sharedRank (B := B) W Z)
    (hm : W.V.pointOrbitRank u = a ∨ W.V.pointOrbitRank x = a) :
    W.V.pointOrbitRank u = a ∧ W.V.pointOrbitRank x = a ∧ (W.V.frozenPair u).pointOrbitRank x = a := by
  refine full_pair W hf hs hm ?_
  rcases hm with hu|hx
  swap
  · have ht := increment_le_of_shared_rank (B := B) W hz
    omega
  have ht := (MovingField.right (L) (R)).increment (C).smooth
    (show point (Secants.pair B u x) ≤ Z from singleton_subset_iff.mpr hz)
  rw [Variation.domain_point, Variation.domain_point] at ht
  change (W.V.frozenPair u).pointOrbitRank x - W.V.pointOrbitRank x ≤ (J).data.a Z - (R).V.data.a Z at ht
  have hl : (L).V.data.a Z ≤ a := ((W.V.pullback_ranks (B.M.regular_fst B.M) B.smooth _).2).le.trans (W.V.domain_mono (le_whole _))
  have hr := (Variation.plus_monodromy_bounds (B := C) (L) (R) Z).2
  change (J).data.a Z - (J).restrictedMonodromyRank (A := C) Z ≤
    (L).V.data.a Z - (L).V.restrictedMonodromyRank (A := C) Z +
    ((R).V.data.a Z - (R).V.restrictedMonodromyRank (A := C) Z) at hr
  unfold sharedRank at h
  omega

end
end ZilberPink.Coordinates.FrozenOne

/-!
## A uniform denominator for shared motion

The bound works simultaneously for all anchors and partners on
a smooth base. No arithmeticity or optimality is required.
-/

namespace ZilberPink.Coordinates.FrozenOne
open Set WeightedVariation ModelConjugation OrbitLoss RationalAdvance Dominant
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w) {z : B.X}
    (hf : W.V.FullMonodromyLie B.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (W.V.rational_algebraicMonodromy z)))
local notation "E" => whole B.X
local notation "a" => W.V.data.a E
local notation "C" => B.product B
local notation "J" => WeightedVariation.V (W.externalPair (A := B) (B := B) W)
local notation "L" => WeightedVariation.pullback (B.M.regular_fst B.M) W
local notation "R" => WeightedVariation.pullback (B.M.regular_snd B.M) W

theorem denominator_square_point (u x : B.X) :
    lieDenominator (B := C) (J) (point (Secants.pair B u x)) =
      lieDenominator (B := B) (W.V.frozenPair u) (point x) := by
  let Q := (W.V.frozenPair u).gradingProjector x
  exact (point_least (B := C) (J) (Secants.pair B u x) Q).unique (point_least (B := B) (W.V.frozenPair u) x Q)

include hf hs in
/-- Positive shared rank at a maximal endpoint forces equality
of the individual and joint ranks. Any of three dimension tests
then gives a bound independent of both endpoints. -/
theorem shared_denominator :
    ∃ N : ℕ, ∀ u x : B.X, (W.V.pointOrbitRank u = a ∨ W.V.pointOrbitRank x = a) →
      ∀ Z : Subvariety (B.product B).X, Secants.pair B u x ∈ (Z : Set (B.product B).X) →
        0 < sharedRank (B := B) W Z →
        (min (pointHorizontalRank (B := B) W.V u) (pointHorizontalRank (B := B) W.V x) < a ∨
          2 * sdim E - sdim Z < a ∨ 2 * W.V.data.p E - (J).data.p Z < a) →
        lieDenominator (B := B) (W.V.frozenPair u) (point x) ≤ N := by
  obtain ⟨_, N, _, _, hN⟩ := external_cover W W hf hs hs
  refine ⟨N, fun u x hm Z hz ht hd => ?_⟩
  obtain ⟨hu, hx, _⟩ := maximal_of_shared W hf hs hz ht hm
  have hp := bothPeriods_of_shared W ht
  have h := proper_of_shared W hf ht
  rw [external_additive W W hf] at h
  have hc : sdim (whole (C).X) = 2 * sdim E :=
    ((congrArg sdim (B.M.productVariety_whole B.M).symm).trans
      (B.M.sdim_productVariety B.M E E)).trans (two_mul _).symm
  rw [← denominator_square_point W u x]
  refine (hN u x Z hu hx hz (hp true) (hp false) h ?_).2.2
  rwa [hc, external_period W W, ← two_mul]

include hf hs in
/-- The test can be made on the base alone if the horizontal
rank is smaller than the orbit dimension, or if the latter is
at least twice the period dimension. -/
theorem motion_denominator :
    ∃ N : ℕ, ∀ u x : B.X, (W.V.pointOrbitRank u = a ∨ W.V.pointOrbitRank x = a) →
      SharedMotion (B := B) W u x →
      (pointHorizontalRank (B := B) W.V u < a ∨ 2 * W.V.data.p E ≤ a) →
      lieDenominator (B := B) (W.V.frozenPair u) (point x) ≤ N := by
  obtain ⟨N, hN⟩ := shared_denominator W hf hs
  refine ⟨N, fun u x hm ⟨Z, hz, hr⟩ h => ?_⟩
  have ht : 0 < sharedRank (B := B) W Z := (Int.natCast_nonneg _).trans_lt hr
  refine hN u x hm Z hz ht ?_
  rcases h with h|h
  · exact .inl ((min_le_left ..).trans_lt h)
  have hp := bothPeriods_of_shared W ht true
  have hj : 0 < (J).data.p Z := hp.trans_le ((MovingField.left (L) (R)).period_le (C).smooth Z)
  right; right; omega

end
end ZilberPink.Coordinates.FrozenOne

/-!
## Aligning the two estimates at a maximal anchor

For fully moving rationally simple systems, assume the anchor has
maximal rank and is optimal for its frozen system. If the horizontal
rank is smaller than the orbit dimension or the latter is at least
twice the period dimension, both arithmetic tests on *new* optimal
points need only cover the very same isolated reciprocal pairs.
-/

namespace ZilberPink.Coordinates.FrozenOne
open Set RankSections WeightedVariation OrbitLoss RationalAdvance ConjugateCount
noncomputable section

variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w) {u x : B.X}
local notation "E" => whole B.X

/-- Joint rank equal to both individual ranks gives equality of
all the defects obtained by freezing either of the two fibers. -/
theorem frozen_defect_eq (hx : W.V.pointOrbitRank x = W.V.pointOrbitRank u)
    (he : (W.V.frozenPair u).pointOrbitRank x = W.V.pointOrbitRank u) :
    (W.V.frozenPair u).data.e = (W.V.frozenPair x).data.e := by
  let L := W.freeze u
  let R := W.freeze x
  have h (t : B.X) : (W.V.frozenPair u).pointOrbitRank t = (W.V.frozenPair x).pointOrbitRank t := by
    have hu : (L.plus R).V.pointOrbitRank t = L.V.pointOrbitRank t := he
    have hv : (L.plus R).V.pointOrbitRank t = R.V.pointOrbitRank t := he.trans hx.symm
    exact (point_rank_plus_of_representation (MovingField.left L R) (.refl W.V) t hu rfl).symm.trans
      (point_rank_plus_of_representation (MovingField.right L R) (.refl W.V) t hv rfl)
  funext Y
  rw [Variation.source_defect_sdim, Variation.source_defect_sdim,
    Variation.orbit_shift_of_points (fun t => sub_eq_zero.mpr (h t)) Y, add_zero]

variable (V : WeightedVariation B.M 0) (u : B.X)
local notation "a" => V.V.data.a E
local notation "J" => V.V.frozenPair u

theorem reciprocal_of_maximal (hf : V.V.FullMonodromyLie B.smooth u)
    (hs : NoProperRationalIdeal (lieSpace (V.V.rational_algebraicMonodromy u)))
    (hd : 0 < sdim E) (h₀ : u ∈ optimalPoints (J) E)
    (hx : x ∈ optimalPoints (J) E) (hm : V.V.pointOrbitRank x = a) :
    x ∈ reciprocal (B := B) V u := by
  have h := hx.2 E Subset.rfl (lt_of_le_of_ne hx.1 (ne_of_apply_ne sdim ((B.point_dim x).trans_lt hd).ne))
  rw [Variation.source_defect_point, defect_of_full V u hf] at h
  obtain ⟨hu, _, hr⟩ := full_pair V (u := u) hf hs (.inr hm) (by omega)
  have he := frozen_defect_eq V (hm.trans hu.symm) (hr.trans hu.symm)
  have ho : optimalPoints (J) E = optimalPoints (V.V.frozenPair x) E := by
    unfold optimalPoints
    rw [he]
  exact ⟨hx, ho ▸ h₀, ho ▸ hx, hm.trans hu.symm⟩

/-- A degree test only on the points where strict-drop transport
is still required by the anchored criterion. -/
def isolatedPartnerEstimate : Prop :=
  ∀ S : Finset ℂ, ∃ A k : ℕ, ∀ x ∈ BKU.transportPoints (B := B) V u, ∀ j, B.M.rep x j ≠ 0 →
    let d := relDegree S (B.M.chart j x)
    0 < d → lieDenominator (B := B) (J) (point x) ≤ A * (1 + d)^k

theorem simple_anchor_degree_iff (hf : V.V.FullMonodromyLie B.smooth u)
    (hs : NoProperRationalIdeal (lieSpace (V.V.rational_algebraicMonodromy u)))
    (hd : 0 < sdim E) (h₀ : u ∈ optimalPoints (J) E) (hu : V.V.pointOrbitRank u = a)
    (hh : pointHorizontalRank (B := B) V.V u < a ∨ 2 * V.V.data.p E ≤ a) :
    DegreeEstimate (J) E ↔ DegreeEstimate V.V E ∧ isolatedPartnerEstimate (B := B) V u := by
  constructor
  · intro h
    refine ⟨degree_of_partner V V u hf hs hu le_rfl hd h, fun S => ?_⟩
    obtain ⟨A, k, hA⟩ := h S
    exact ⟨A, k, fun x hx => hA x hx.1.1⟩
  rintro ⟨hb, hi⟩ S
  obtain ⟨N, hN⟩ := motion_denominator V hf hs
  obtain ⟨A, k, hA⟩ := hb S
  obtain ⟨C, m, hC⟩ := hi S
  let D := lieDenominator (B := B) V.V (point u)
  let F := max N (max (D * A) C)
  refine ⟨F, max k m, fun x hx j hj ho => ?_⟩
  let d := 1 + relDegree S (B.M.chart j x)
  have hd' : 0 < d := Nat.add_pos_left zero_lt_one _
  have hh' {i e : ℕ} (h₁ : i ≤ F) (h₂ : e ≤ max k m) : i * d^e ≤ F * d^(max k m) :=
    Nat.mul_le_mul h₁ (Nat.pow_le_pow_right hd' h₂)
  rcases ((V.V.domain_isGreatest E).2 ⟨x, mem_univ x, rfl⟩).lt_or_eq with hl|hl
  · obtain ⟨hx', _, hb'⟩ := smaller_partner V x V u hf hs hu hx (hl.trans_eq hu.symm)
    refine hb'.trans ((Nat.mul_le_mul_left D (hA x hx' j hj ho)).trans ?_)
    rw [← mul_assoc]
    exact hh' ((le_max_left ..).trans (le_max_right ..)) (le_max_left ..)
  by_cases ht : SharedMotion (B := B) V u x
  · exact ((hN u x (.inl hu) ht hh).trans (le_max_left ..)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hd' _))
  have h := hC x ⟨reciprocal_of_maximal V u hf hs hd h₀ hx hl, ht⟩ j hj ho
  exact h.trans (hh' ((le_max_right ..).trans (le_max_right ..)) (le_max_right ..))

end
end ZilberPink.Coordinates.FrozenOne
