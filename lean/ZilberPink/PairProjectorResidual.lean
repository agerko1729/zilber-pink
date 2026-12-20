import ZilberPink.ZilberPinkFactors
import ZilberPink.SpinProductRepresented

/-!
# Removing lists with rational ternary monodromy ideals from the envelope estimate
-/

namespace ZilberPink.Coordinates.PairProjector

open Function Set Filter
open scoped Topology
noncomputable section

open WeightedVariation IrreducibleFactors
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}

open AffinePrincipal PointExcess ModelObj

/-- At least one member must have a simple monodromy ideal which
is nonrational or has dimension different from three. -/
def ResidualEnvelope : Prop :=
  ∀ (d : ℕ) (q : RationalPolynomial d) (hq : q ≠ 0), let A := obj (rationalMap d q) (rationalMap_ne hq)
    let hb := CMSweep.stable_open q hq
    ∀ (z : A.X) (Y : Subvariety A.X) (K : List (WeightedVariation A.M 0)), 0 < d → K.Nodup →
      K.length ≤ 2 * ((sdim (hb.envelope Y)).toNat + 1) → (∀ T ∈ K, Factor (B:=A) z T) →
      (∃ T ∈ K, ¬ SpinProduct.FullTernary (A:=A) T.V) →
      sdim (hb.envelope Y) < (sum K).V.data.a Y → Bound (B:=A) K Y (exceptional (B:=A) hb Y (sum K).V)

theorem envelope_iff_residual : EnvelopeEstimate ↔ ResidualEnvelope := by
  constructor
  · intro h d q hq A hb z Y K hd hk hn hf _ hg
    exact h d q hq z Y K hd hk hn hf hg
  intro h d q hq A hb z Y K hd hk hn hf hg
  by_cases he : ∃ T ∈ K, ¬ SpinProduct.FullTernary (A:=A) T.V
  · exact h d q hq z Y K hd hk hn hf he hg
  push Not at he
  have ha := SpinProduct.principal_list (rationalMap_ne hq) (rationalMap_algebraic q) K he
  rw [exceptional_empty (B:=A) hb Y ha]
  exact ⟨0,fun _ hx => hx.elim⟩

theorem rational_iff_residual : RationalPointTest ↔ ArithmeticEstimate ∧ ResidualEnvelope := by
  rw [rational_iff_estimates,envelope_iff_residual]

theorem analytic_iff_residual (h : ScottMotion.RealSites.PoleData.ResidualCertificates) :
    AnalyticZilberPink ↔ ArithmeticEstimate ∧ ResidualEnvelope := by
  rw [analyticZilberPink_iff_irreducibleEstimates h,envelope_iff_residual]

end
end ZilberPink.Coordinates.PairProjector
