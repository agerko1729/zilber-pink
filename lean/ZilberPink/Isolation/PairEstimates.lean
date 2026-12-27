import ZilberPink.Isolation.Arithmetic
import ZilberPink.HodgeHeight.Pairs

/-!
# Arithmetic growth only on individual and pairwise losses

The point is tested for optimality on the whole list. Every
individual loss and every dependent pair losing rank on this
input must satisfy the degree bound at the point, including
when the point is not optimal for those smaller systems.
-/

namespace ZilberPink.Coordinates.OrbitLoss
open Set Classical WeightedVariation RationalAdvance ConjugateCount ModelConjugation
noncomputable section
variable {B : ModelObj} {w : ℤ} (L : List (WeightedVariation B.M w))
    (Y : Subvariety B.X) (T : Set B.X)

/-- The same field and polynomial must work for the whole list.
The quantity on the right uses the degree of the base point. -/
def PairDegreeBound : Prop :=
  ∀ R : Finset ℂ, ∃ S : Finset ℂ, R ⊆ S ∧ ∃ a k : ℕ, ∀ x ∈ T, ∀ j, B.M.rep x j ≠ 0 →
    let d := relDegree S (B.M.chart j x)
    0 < d → LosingDenominators (B := B) L Y (point x) ((1 + a) * (1 + d)^k)

theorem pairDegreeBound_of_finite (hf : T.Finite) : PairDegreeBound (B := B) L Y T := by
  let H := L.toFinset
  letI := hf.to_subtype
  obtain ⟨a, ha⟩ := Finite.exists_le (fun t : ↥H × ↥T => lieDenominator (B := B) t.1.val.V (point t.2.val))
  obtain ⟨b, hb⟩ := Finite.exists_le
    (fun t : ↥H × ↥H × ↥T => lieDenominator (B := B) (t.1.val.plus t.2.1.val).V (point t.2.2.val))
  refine fun R => ⟨R, fun _ h => h, a + b, 0, ?_⟩
  intro x hx j _ d _
  simp only [pow_zero, mul_one]
  constructor
  · intro U hu _
    exact (ha (⟨U, List.mem_toFinset.mpr hu⟩, ⟨x, hx⟩)).trans (by omega)
  intro U V h _ _
  have hu := List.mem_toFinset.mpr (h.subset (show U ∈ [U, V] by simp))
  have hv := List.mem_toFinset.mpr (h.subset (show V ∈ [U, V] by simp))
  exact (hb (⟨U, hu⟩, ⟨V, hv⟩, ⟨x, hx⟩)).trans (by omega)

variable {L Y T}

theorem PairDegreeBound.full (h : PairDegreeBound (B := B) L Y T) (ht : T ⊆ Y) :
    DegreeBoundOn (B := B) (sum L).V T := by
  obtain ⟨C, e, hC⟩ := denominator_of_losing_pairs (B := B) L Y
  intro R
  obtain ⟨S, hs, a, k, hb⟩ := h R
  refine ⟨S, hs, C * (1 + a)^e, k * e, ?_⟩
  intro x hx j hj d hd
  have hm : 1 ≤ (1 + a) * (1 + d)^k := by
    exact (Nat.le_add_right 1 a).trans (le_mul_of_one_le_right' (one_le_pow₀ (Nat.le_add_right 1 d)))
  exact (hC (point x) (singleton_subset_iff.mpr (ht hx)) _ hm (hb x hx j hj hd)).trans_eq
    (by rw [mul_pow, pow_mul, mul_assoc])

end
end ZilberPink.Coordinates.OrbitLoss

namespace ZilberPink.Coordinates.OrbitLoss
open Classical Set WeightedVariation ModelConjugation RationalAdvance
noncomputable section

/-- The rank test and the polynomial estimates in field degree.
On the larger low-level lists no denominator of a system of
three or more summands occurs. -/
def IsolatedPairArithmetic : Prop := IsolatedFactorTest fun B H Y T =>
  CoversOpenDrops (B := B) (sum H.toList).V Y T →
    let X := testedPoints (B := B) H Y T
    RemainingGain (B := B) H Y X ∧ PairDegreeBound (B := B) H.toList Y X

/-- A proper-map Zilber–Pink criterion. It suffices to bound
denominators on every singleton losing rank and every dependent
pair losing rank. The inequality transporting an excess is separate. -/
theorem conjecture_iff_isolated_pair_arithmetic : BKU.Conjecture ↔ IsolatedPairArithmetic := by
  constructor
  · intro h B d z H Y hd he hf ha hr hp
    obtain ⟨hi, hl⟩ := isolated_finiteness h B d z H Y hd he hf ha hr hp
    obtain ⟨ai, al⟩ := conjecture_iff_isolated_arithmetic.mp h B d z H Y hd he hf ha hr hp
    exact ⟨fun hc ho => ⟨(ai hc ho).1, pairDegreeBound_of_finite H.toList Y _ ((hi hc).subset fun _ hx => hx.1)⟩,
      fun hc ho => ⟨(al hc ho).1, pairDegreeBound_of_finite H.toList Y _ ((hl hc).subset fun _ hx => hx.1)⟩⟩
  intro h
  apply conjecture_iff_isolated_arithmetic.mpr
  intro B d z H Y hd he hf ha hr hp
  obtain ⟨hi, hl⟩ := h B d z H Y hd he hf ha hr hp
  exact ⟨fun hc ho => ⟨(hi hc ho).1, (hi hc ho).2.full (fun _ hx => hx.1.2.1)⟩,
    fun hc ho => ⟨(hl hc ho).1, (hl hc ho).2.full (fun _ hx => hx.1.1.1)⟩⟩

end
end ZilberPink.Coordinates.OrbitLoss
