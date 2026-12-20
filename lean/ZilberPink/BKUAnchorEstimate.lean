import ZilberPink.BKUAnchorPartition
import ZilberPink.PairProjectorResidual
import ZilberPink.BKURealizations

/-!
# The pair estimate on large residual losses
-/

namespace ZilberPink.Coordinates.PairProjector

open Function Set Filter
open scoped Topology
noncomputable section

open WeightedVariation IrreducibleFactors
variable {B : ModelObj} {w : ℤ}

open AffinePrincipal PointExcess ModelObj

/-- Only large losses with no strict defect drop between the
arithmetic envelopes enter this bound. The estimate is open. -/
def ResidualDropEstimate : Prop :=
  ∀ (d : ℕ) (q : RationalPolynomial d) (hq : q ≠ 0), let A := obj (rationalMap d q) (rationalMap_ne hq)
    let hb := CMSweep.stable_open q hq
    ∀ (z : A.X) (Y : Subvariety A.X) (K : List (WeightedVariation A.M 0)), 0 < d → K.Nodup →
      K.length ≤ 2 * ((sdim (hb.envelope Y)).toNat + 1) → (∀ T ∈ K, Factor (B:=A) z T) →
      (∃ T ∈ K, ¬ SpinProduct.FullTernary (A:=A) T.V) →
      sdim (hb.envelope Y) < (sum K).V.data.a Y → Bound (B:=A) K Y ((sum K).V.residualDrops (B:=A) hb Y)

theorem envelope_iff_residual_drops (ha : ArithmeticEstimate) : EnvelopeEstimate ↔ ResidualDropEstimate := by
  rw [envelope_iff_residual]
  constructor
  · intro h d q hq A hb z Y K hd hk hl ht hm' hr
    exact (h d q hq z Y K hd hk hl ht hm' hr).subset ((sum K).V.residual_subset hb Y)
  intro h d q hq A hb z Y K hd hk hl ht hm' hr
  have hp := (arithmetic_iff_estimate.mpr ha).competitors hb (sum K).V _ (hb.envelope Y).isClosed
  have hm := (bound_iff_residual (B:=A) hb K Y hp).mpr (h d q hq z Y K hd hk hl ht hm' hr)
  exact hm.subset (fun _ hx => hx.1)

theorem rational_iff_residual_drops : RationalPointTest ↔ ArithmeticEstimate ∧ ResidualDropEstimate := by
  rw [rational_iff_estimates]
  exact ⟨fun h => ⟨h.1,(envelope_iff_residual_drops h.1).mp h.2⟩,
    fun h => ⟨h.1,(envelope_iff_residual_drops h.1).mpr h.2⟩⟩

end
end ZilberPink.Coordinates.PairProjector

namespace ZilberPink.Coordinates.BKU

theorem iff_residual_drops_of_traces (h : TubeModel.IntegralConjugateTraces) :
    Conjecture ↔ PairProjector.ArithmeticEstimate ∧ PairProjector.ResidualDropEstimate :=
  (conjecture_iff_analytic.trans
    (TubeModel.analyticZilberPink_iff_rational_of_integral_traces h)).trans PairProjector.rational_iff_residual_drops

theorem iff_residual_drops_of_realizations (h : RemainingRealizations) :
    Conjecture ↔ PairProjector.ArithmeticEstimate ∧ PairProjector.ResidualDropEstimate :=
  (iff_rational_of_realizations h).trans PairProjector.rational_iff_residual_drops

end ZilberPink.Coordinates.BKU
