import ZilberPink.BKUJointGain
import ZilberPink.BKUFiberBranchAdditive
import ZilberPink.PairDropList

/-!
# A list bound retaining the joint gain of any specified subsystem
-/

namespace ZilberPink.Coordinates.JointCentralizer

open Function Set Filter
open scoped Topology
noncomputable section

open WeightedVariation Classical
variable {B : ModelObj} {w : ℤ} (hb : B.M.StableOverAlgebraics) (Y : Subvariety B.X)
local notation "W" => WeightedVariation B.M w

/-- Monodromy on Y accounts for this many fewer directions than
the generic Hodge group on its arithmetic envelope. -/
def remainder (U : W) : ℤ := U.V.data.a (hb.envelope Y) - U.V.restrictedMonodromyRank Y

theorem remainder_nonneg (U : W) : 0 ≤ remainder hb Y U :=
  sub_nonneg.mpr ((U.V.restrictedMonodromyRank_bounds Y).2.trans (U.V.domain_mono (hb.le_envelope Y)))

def gain (L : List W) : ℤ := (sum L).V.envelopeGain hb Y

theorem gain_mono {L K : List W} (h : K ⊆ L) : gain hb Y K ≤ gain hb Y L :=
  (representation_sum K fun _ hh => (quotient_of_mem (h hh)).representation).gain_le_of_representation hb Y

theorem gain_cons_le (U : W) (L : List W) : gain hb Y (U :: L) ≤ gain hb Y L + remainder hb Y U := by
  let V := sum L
  have he (Z : Subvariety B.X) : (U.plus V).V.data.a Z = (V.plus U).V.data.a Z :=
    V.V.directSum_rank_comm U.V (U.weight.trans V.weight.symm) Z
  change (U.plus V).V.data.a (hb.envelope Y) - (U.plus V).V.data.a Y ≤ _
  rw [he,he]
  exact V.V.directSum_envelope_gain U.V (V.weight.trans U.weight.symm) hb Y

/-- The retained list is charged only for its joint gain.
Repeated members of the remaining list are allowed. -/
theorem gain_bound (L K : List W) :
    gain hb Y L ≤ gain hb Y K + (L.map fun U => if U ∈ K then 0 else remainder hb Y U).sum := by
  refine (gain_mono hb Y (L := L ++ K) (fun _ h => List.mem_append_left K h)).trans ?_
  induction L with
  | nil => simp
  | cons U L ih =>
    rw [List.cons_append, List.map_cons, List.sum_cons]
    by_cases h : U ∈ K
    · rw [if_pos h,zero_add]
      refine (gain_mono hb Y ?_).trans ih
      intro T hT
      exact (List.mem_cons.mp hT).elim (fun he => he.symm ▸ List.mem_append_right _ h) id
    rw [if_neg h]
    have hh := gain_cons_le hb Y U (L ++ K)
    omega

/-- Keeping just the factors with positive remainder leaves the
increase in joint orbit dimension exactly unchanged. -/
def remaining (L : List W) : List W := L.filter fun U => decide (0 < remainder hb Y U)

theorem mem_remaining (L : List W) (U : W) :
    U ∈ remaining hb Y L ↔ U ∈ L ∧ 0 < remainder hb Y U := by
  simp [remaining]

theorem gain_eq_of_retained {L K : List W} (hk : K ⊆ L) (hh : remaining hb Y L ⊆ K) :
    gain hb Y L = gain hb Y K := by
  refine le_antisymm ?_ (gain_mono hb Y hk)
  have hz : (L.map fun U => if U ∈ K then 0 else remainder hb Y U).sum = 0 := by
    apply List.sum_eq_zero
    intro t ht
    obtain ⟨U,hU,rfl⟩ := List.mem_map.mp ht
    by_cases hk' : U ∈ K
    · rw [if_pos hk']
    rw [if_neg hk']
    exact le_antisymm (le_of_not_gt fun h => hk' (hh ((mem_remaining hb Y L U).mpr ⟨hU,h⟩)))
      (remainder_nonneg hb Y U)
  simpa only [hz,add_zero] using gain_bound hb Y L K

theorem gain_remaining (L : List W) : gain hb Y L = gain hb Y (remaining hb Y L) :=
  gain_eq_of_retained hb Y (fun _ h => ((mem_remaining hb Y L _).mp h).1) (fun _ h => h)

end
end ZilberPink.Coordinates.JointCentralizer
