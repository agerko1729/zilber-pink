import ZilberPink.IrredFactorsExcess
import ZilberPink.OwnEnvelopeComparison
import ZilberPink.OwnEnvelopeRank

/-!
# Selecting short lists for simultaneous excess on two arithmetic envelopes
-/

namespace ZilberPink.Coordinates.IrreducibleFactors

open Function Set Filter
open scoped Topology
noncomputable section

open WeightedVariation SpinSweep
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}

open AffinePrincipal PointExcess ModelObj

variable (hb : B.M.StableOverAlgebraics) (Y : Subvariety B.X)

def cutoff := 1 + (sdim (hb.envelope Y) - sdim Y)

/-- The loss inside the input exceeds the dimension of its arithmetic
envelope. The point has positive excess inside its own envelope. -/
def exceptional (V : Variation B.M r) : Set B.X :=
  {x ∈ PointExcess.drops False V Y (cutoff hb Y) | 1 ≤ OwnEnvelope.excess hb V x}

theorem one_le_cutoff : 1 ≤ cutoff hb Y := by
  have ht := (sdim_strictMono B.smooth.1).monotone (hb.le_envelope Y)
  unfold cutoff
  omega

theorem exceptional_empty (h : V.ArithmeticSpecials (B:=B)) : exceptional hb Y V = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨_,ht⟩
  rw [OwnEnvelope.excess_of_arithmetic_specials hb V h] at ht
  have hl : 0 ≤ sdim (hb.envelope (point x)) := Int.natCast_nonneg _
  omega

theorem dense_exceptional (h : V.BoundsArithmeticDrops (hb.envelope Y))
    (hd : PointExcess.Dense False V Y (cutoff hb Y)) :
    (Y : Set B.X) ⊆ closure (exceptional hb Y V) := by
  obtain ⟨D,hD,hn,he⟩ := OwnEnvelope.generic_excess hb V Y h
  have ht : (Y : Set B.X) ⊆ D ∪ closure (exceptional hb Y V) := by
    refine hd.trans (closure_minimal ?_ (hD.union isClosed_closure))
    intro x hx
    by_cases hw : x ∈ D
    · exact .inl hw
    have hg := he x hx.1 hw
    have hk := hx.2.2
    unfold cutoff at hk
    exact .inr (subset_closure ⟨hx,by omega⟩)
  exact (isPreirreducible_iff_isClosed_union_isClosed.mp Y.isIrreducible.2 _ _ hD isClosed_closure ht).resolve_left hn

theorem not_dense_exceptional (h : V.FiniteOptima) : ¬ (Y : Set B.X) ⊆ closure (exceptional hb Y V) := by
  intro hd
  have hh : PointExcess.Dense False V Y (cutoff hb Y) := hd.trans (closure_mono fun _ hx => hx.1)
  exact not_dense_of_finite h (hh.mono (one_le_cutoff hb Y))

end
end ZilberPink.Coordinates.IrreducibleFactors
