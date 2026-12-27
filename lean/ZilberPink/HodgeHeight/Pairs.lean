import ZilberPink.HodgeHeight.PairConstraints
import ZilberPink.HodgeHeight.Intersections
import ZilberPink.MovingPeriods.VeryGeneral
import ZilberPink.MTListSingle
import ZilberPink.HodgeHeight.AdditiveSums
import ZilberPink.PairLossSets
import ZilberPink.GlobalCounts.Weights

/-!
# Polynomial control by sublists of length at most two

Constants depend on the list, not on the point, its marking
or the bound supplied for the shorter lists.
-/

namespace ZilberPink.Coordinates.RationalAdvance
open WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ}
local notation "W" => WeightedVariation B.M w

def PairDenominators (L : List W) (x : B.X) (N : ℕ) : Prop :=
  ∀ K : List W, K.Sublist L → K.length ≤ 2 → lieDenominator (B := B) (sum K).V (point x) ≤ N

theorem triple_denominator (U V T : W) :
    ∃ C e : ℕ, ∀ (x : B.X) (N : ℕ), 1 ≤ N →
      lieDenominator (B := B) (U.plus V).V (point x) ≤ N →
      lieDenominator (B := B) (U.plus T).V (point x) ≤ N →
      lieDenominator (B := B) (V.plus T).V (point x) ≤ N →
      lieDenominator (B := B) (U.plus (V.plus T)).V (point x) ≤ C * N^e := by
  obtain ⟨C, e, h⟩ := GradingProjector.denominator_of_intersection (B := B) (U.plus (V.plus T)).V 3
  exact ⟨C, e, fun x N hn hu hv ht => h x N hn (TripleCut.cuts (B := B) U V T x)
    (TripleCut.bounded_cuts U V T x hu hv ht) (TripleCut.intersection_le U V T x)⟩

theorem denominator_of_pairs (L : List W) : ∃ C e : ℕ, ∀ x : B.X, ∀ N : ℕ, 1 ≤ N →
      PairDenominators (B := B) L x N → lieDenominator (B := B) (sum L).V (point x) ≤ C * N^e := by
  generalize he : L.length = n
  induction n using Nat.strong_induction_on generalizing L with
  | h n ih =>
    by_cases small : L.length ≤ 2
    · exact ⟨1, 1, fun x N _ hN => by simpa using hN L (.refl L) small⟩
    rcases L with _ | ⟨U, L⟩
    · simp at small
    rcases L with _ | ⟨V, L⟩
    · simp at small
    have hlen : L.length + 1 < n := by simp only [List.length_cons] at he; omega
    obtain ⟨a, p, ha⟩ := ih _ hlen (U :: L) rfl
    obtain ⟨b, q, hb⟩ := ih _ hlen (V :: L) rfl
    obtain ⟨c, t, hc⟩ := triple_denominator (B := B) U V (sum L)
    let d := 1 + a + b
    let m := 1 + p + q
    refine ⟨c * d^t, m * t, ?_⟩
    intro x N hn hN
    have sub (K : List W) (hK : K.Sublist (U :: V :: L)) : PairDenominators (B := B) K x N :=
      fun D hD => hN D (hD.trans hK)
    have hu := ha x N hn (sub _ (((List.Sublist.refl L).cons V).cons_cons U))
    have hv := hb x N hn (sub _ ((List.Sublist.refl (V :: L)).cons U))
    have hp := hN [U, V] (((List.nil_sublist L).cons_cons V).cons_cons U) (by simp)
    change lieDenominator (U.plus (sum [V])).V (point x) ≤ N at hp
    rw [sum_singleton] at hp
    have bound (A k : ℕ) (hA : A ≤ d) (hk : k ≤ m) : A * N^k ≤ d * N^m :=
      Nat.mul_le_mul hA (Nat.pow_le_pow_right hn hk)
    have h₀ : N ≤ d * N^m := by
      simpa using bound 1 1 (by unfold d; omega) (by unfold m; omega)
    exact (hc x _ (hn.trans h₀) (hp.trans h₀)
      (hu.trans (bound a p (by unfold d; omega) (by unfold m; omega)))
      (hv.trans (bound b q (by unfold d; omega) (by unfold m; omega)))).trans_eq
        (by rw [mul_pow, pow_mul, mul_assoc])

end
end ZilberPink.Coordinates.RationalAdvance

/-!
## Discarding unchanged singles and independent pairs

Only a point loss relative to the input has a denominator to
bound. For pairs there must also be a dependence at the point.
-/

namespace ZilberPink.Coordinates.RationalAdvance
open Set Classical WeightedVariation Dominant
noncomputable section
variable {B : ModelObj} {w : ℤ}
local notation "W" => WeightedVariation B.M w

/-- The hypothesis may be empty even for a nonempty list. -/
def LosingDenominators (L : List W) (Y Z : Subvariety B.X) (N : ℕ) : Prop :=
  (∀ U ∈ L, U.V.data.a Z < U.V.data.a Y → lieDenominator (B := B) U.V Z ≤ N) ∧
  ∀ U V : W, [U, V].Sublist L → (U.plus V).V.data.a Z < (U.plus V).V.data.a Y →
    (U.plus V).V.data.a Z < U.V.data.a Z + V.V.data.a Z →
    lieDenominator (B := B) (U.plus V).V Z ≤ N

private theorem unchanged (U : W) {Y : Subvariety B.X} {x : B.X}
    (hx : x ∈ (Y : Set B.X)) (he : U.V.data.a Y ≤ U.V.pointOrbitRank x) :
    lieDenominator (B := B) U.V (point x) = lieDenominator U.V Y := by
  exact U.point_denominator_at_max hx (le_antisymm ((U.V.domain_isGreatest Y).2 ⟨x, hx, rfl⟩) he)

private theorem unchanged_empty (Y : Subvariety B.X) (x : B.X) (hx : x ∈ (Y : Set B.X)) :
    lieDenominator (B := B) (empty B.M w).V (point x) = lieDenominator (empty B.M w).V Y := by
  obtain ⟨y, _, he⟩ := ((empty B.M w).V.domain_isGreatest Y).1
  apply unchanged (empty B.M w) hx
  rw [← he]
  have hzero (z : B.X) : (empty B.M w).V.pointOrbitRank z = 0 := by
    apply Filtered.rank_eq_zero_of_le
    intro T _
    rw [Subsingleton.elim (α := Mat 0) T 0]
    exact Submodule.zero_mem _
  rw [hzero, hzero]

private theorem losses_to_pairs
    (L : List W) (Y : Subvariety B.X) : ∃ C e : ℕ, 1 ≤ C ∧
      ∀ x ∈ (Y : Set B.X), ∀ N : ℕ, 1 ≤ N → LosingDenominators (B := B) L Y (point x) N →
        PairDenominators (B := B) L x (C * N^e) := by
  let cost (U : W) := 1 + lieDenominator U.V Y
  have one (U : W) (hu : U ∈ L) (x : B.X) (hx : x ∈ (Y : Set B.X))
      (N : ℕ) (hn : 1 ≤ N) (hN : LosingDenominators (B := B) L Y (point x) N) :
      lieDenominator U.V (point x) ≤ cost U * N := by
    by_cases hp : U.V.pointOrbitRank x < U.V.data.a Y
    · exact (hN.1 U hu (by rwa [Variation.domain_point])).trans (le_mul_of_one_le_left' (by unfold cost; omega))
    rw [unchanged U hx (le_of_not_gt hp)]
    exact (show lieDenominator U.V Y ≤ cost U by unfold cost; omega).trans (le_mul_of_one_le_right' hn)
  have two (K : List W) (hs : K.Sublist L) (hl : K.length ≤ 2) :
      ∃ a k : ℕ, ∀ x ∈ (Y : Set B.X), ∀ N : ℕ, 1 ≤ N → LosingDenominators (B := B) L Y (point x) N →
        lieDenominator (sum K).V (point x) ≤ a * N^k := by
    rcases K with _ | ⟨U, K⟩
    · exact ⟨lieDenominator (empty B.M w).V Y, 0, fun x hx _ _ _ => by
        simpa only [pow_zero, mul_one] using (unchanged_empty (w := w) Y x hx).le⟩
    have hu := hs.subset (List.mem_cons_self ..)
    rcases K with _ | ⟨V, K⟩
    · rw [sum_singleton]
      exact ⟨cost U, 1, fun x hx N hn hN => by simpa using one U hu x hx N hn hN⟩
    have he : K = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl; omega)
    subst K
    have hv := hs.subset (show V ∈ [U, V] by simp)
    obtain ⟨c, e, hc⟩ := U.additive_point_denominator (B := B) V
    let M := cost U + cost V
    let d := cost (U.plus V) + c * M^e
    refine ⟨d, e + 1, ?_⟩
    intro x hx N hn hN
    change lieDenominator (U.plus (sum [V])).V (point x) ≤ _
    rw [sum_singleton]
    have hd : 1 ≤ d := by unfold d cost; omega
    have h₀ : d ≤ d * N^(e + 1) := le_mul_of_one_le_right' (one_le_pow₀ hn)
    by_cases hp : (U.plus V).V.pointOrbitRank x < (U.plus V).V.data.a Y
    swap
    · rw [unchanged _ hx (le_of_not_gt hp)]
      exact (show lieDenominator (U.plus V).V Y ≤ d by unfold d cost; omega).trans h₀
    by_cases hrel : (U.plus V).V.pointOrbitRank x < U.V.pointOrbitRank x + V.V.pointOrbitRank x
    · exact (hN.2 U V hs (by rwa [Variation.domain_point])
        (by simpa only [Variation.domain_point] using hrel)).trans ((le_self_pow₀ hn (by omega)).trans (le_mul_of_one_le_left' hd))
    have hm : 1 ≤ M * N := hn.trans (le_mul_of_one_le_left' (by unfold M cost; omega))
    have heq : (U.plus V).V.pointOrbitRank x = U.V.pointOrbitRank x + V.V.pointOrbitRank x := by
      have ht : (U.plus V).V.pointOrbitRank x - V.V.pointOrbitRank x ≤ U.V.pointOrbitRank x := by
        rw [PairGain.rank_axisLeft]
        exact Filtered.rank_mono _ (fun A hA => PairGain.project_first U V x ((PairGain.mem_left U V x A).mp hA))
      omega
    have hh := hc x _ hm heq
      ((one U hu x hx N hn hN).trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..)))
      ((one V hv x hx N hn hN).trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..)))
    rw [mul_pow, ← mul_assoc] at hh
    exact hh.trans (Nat.mul_le_mul (Nat.le_add_left ..) (Nat.pow_le_pow_right hn (Nat.le_succ _)))
  let I := {K : ↥L.sublists.toFinset // K.val.length ≤ 2}
  choose c e he using fun K : I => two K.val.val
    (List.mem_sublists.mp (List.mem_toFinset.mp K.val.property)) K.property
  obtain ⟨A, hA⟩ := Finite.exists_le c
  obtain ⟨k, hk⟩ := Finite.exists_le e
  refine ⟨A + 1, k, by omega, fun x hx N hn hN K hs hl => ?_⟩
  let i : I := ⟨⟨K, List.mem_toFinset.mpr (List.mem_sublists.mpr hs)⟩, hl⟩
  exact (he i x hx N hn hN).trans (Nat.mul_le_mul ((hA i).trans (Nat.le_succ _)) (Nat.pow_le_pow_right hn (hk i)))

end
end ZilberPink.Coordinates.RationalAdvance

/-!
## Projection bounds on all irreducible inputs

A mark realizing the joint orbit dimension also realizes every
summand and pair dimension. It computes each of their native
projector denominators in the same marking.
-/

namespace ZilberPink.Coordinates.RationalAdvance
open WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ}
local notation "W" => WeightedVariation B.M w

private theorem at_maximum (L : List W) {Y Z : Subvariety B.X} (x : B.X)
    (hx : x ∈ (Z : Set B.X)) (he : (sum L).V.pointOrbitRank x = (sum L).V.data.a Z)
    {N : ℕ} (hN : LosingDenominators (B := B) L Y Z N) :
    LosingDenominators (B := B) L Y (point x) N := by
  have one (U : W) (hu : U ∈ L) : U.V.pointOrbitRank x = U.V.data.a Z :=
    (quotient_of_mem hu).representation.max_of_max B.smooth hx he
  constructor
  · intro U hu hd
    rw [Variation.domain_point, one U hu] at hd
    rw [unchanged U hx (one U hu).ge]
    exact hN.1 U hu hd
  intro U V hs hd hp
  have hu := hs.subset (show U ∈ [U, V] by simp)
  have hv := hs.subset (show V ∈ [U, V] by simp)
  have hj := (representation_pair (quotient_of_mem hu).representation
    (quotient_of_mem hv).representation).max_of_max B.smooth hx he
  rw [Variation.domain_point, hj] at hd
  rw [Variation.domain_point, Variation.domain_point, Variation.domain_point, hj, one U hu, one V hv] at hp
  rw [unchanged (U.plus V) hx hj.ge]
  exact hN.2 U V hs hd hp

/-- A bound uniform in the irreducible subvariety, in any common
weight. Single factors that retain their rank on the input, and
pairs with additive dimensions on the subvariety, need no estimate. -/
theorem denominator_of_losing_pairs (L : List W) (Y : Subvariety B.X) :
    ∃ C e : ℕ, ∀ Z ≤ Y, ∀ N : ℕ, 1 ≤ N → LosingDenominators (B := B) L Y Z N →
      lieDenominator (B := B) (sum L).V Z ≤ C * N^e := by
  obtain ⟨A, a, hA⟩ := denominator_of_pairs (B := B) L
  obtain ⟨D, d, hd, hD⟩ := losses_to_pairs (B := B) L Y
  refine ⟨A * D^a, d * a, ?_⟩
  intro Z hz N hn hN
  obtain ⟨x, hx, he⟩ := ((sum L).V.domain_isGreatest Z).1
  have hm := at_maximum L x hx he hN
  rw [← unchanged (sum L) hx he.ge]
  exact (hA x _ (hd.trans (le_mul_of_one_le_right' (one_le_pow₀ hn)))
    (hD x (hz hx) N hn hm)).trans_eq (by rw [mul_pow, pow_mul, mul_assoc])

end
end ZilberPink.Coordinates.RationalAdvance

/-!
## Global counting with cutoffs on singles and pairs
-/

namespace ZilberPink.Coordinates.LinearDegree
open Set WeightedVariation RationalAdvance
open private degree_change from ZilberPink.GlobalCounts.Weights
noncomputable section
variable {B : ModelObj} {w : ℤ} (L : List (WeightedVariation B.M w)) (Y : Subvariety B.X)

/-- The sum of geometric degrees grows more slowly than every
positive power of the bound on the single and pair projectors. -/
theorem degree_optima_of_losing_pairs {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : ℝ, 1 ≤ H →
      let O := {Z ∈ optima (sum L).V.data.e (inside (Y : Set B.X)) |
        LosingDenominators (B := B) L Y Z ⌊H⌋₊}
      ∃ hf : O.Finite, ((hf.toFinset.sum (degree B) : ℕ) : ℝ) ≤ c * H^ε := by
  obtain ⟨a, k, h⟩ := denominator_of_losing_pairs L Y
  apply degree_change (degree_optima (sum L).V Y.isClosed) _ a k _ hε
  intro H hH Z hZ
  have hn : 1 ≤ ⌊H⌋₊ := Nat.le_floor (by simpa using hH)
  have hb := h Z hZ.1.1 _ hn hZ.2
  refine ⟨hZ.1, (Nat.cast_le.mpr hb).trans ?_⟩
  rw [Nat.cast_mul, Nat.cast_pow]
  gcongr
  exact Nat.floor_le (zero_le_one.trans hH)

end
end ZilberPink.Coordinates.LinearDegree
