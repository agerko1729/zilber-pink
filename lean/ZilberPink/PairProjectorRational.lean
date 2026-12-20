import ZilberPink.IrredFactorsRational
import ZilberPink.PairProjectorComplex

/-!
# Two estimates for pair projectors on rational affine opens
-/

namespace ZilberPink.Coordinates.PairProjector

open Function Set Filter
open scoped Topology
noncomputable section

open WeightedVariation IrreducibleFactors
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}

open AffinePrincipal PointExcess ModelObj

def ArithmeticEstimate : Prop :=
  ∀ (d : ℕ) (q : RationalPolynomial d) (hq : q ≠ 0), let A := obj (rationalMap d q) (rationalMap_ne hq)
    ∀ (z : A.X) (K : List (WeightedVariation A.M 0)), 0 < d → K.Nodup → K.length ≤ 2 * (d+1) →
      (∀ T ∈ K, Factor (B:=A) z T) → (d:ℤ) < (sum K).V.data.a (whole A.X) →
      Bound (B:=A) K (whole A.X) (PointExcess.drops True (sum K).V (whole A.X) 1)

theorem arithmetic_iff_estimate : RationalSweep.ArithmeticTest ↔ ArithmeticEstimate := by
  constructor
  · intro h d q hq A z K _ _ _ _ _
    exact of_arithmetic (h.competitors (CMSweep.stable_open q hq) (sum K).V) _
  intro h
  apply arithmetic_iff.mpr
  intro d q hq A z K hd hK hn hf ha
  exact (h d q hq z K hd hK hn hf ha).nonDense (fun _ hx => hx.1)

def EnvelopeEstimate : Prop :=
  ∀ (d : ℕ) (q : RationalPolynomial d) (hq : q ≠ 0), let A := obj (rationalMap d q) (rationalMap_ne hq)
    let hb := CMSweep.stable_open q hq
    ∀ (z : A.X) (Y : Subvariety A.X) (K : List (WeightedVariation A.M 0)), 0 < d → K.Nodup →
      K.length ≤ 2 * ((sdim (hb.envelope Y)).toNat + 1) → (∀ T ∈ K, Factor (B:=A) z T) →
      sdim (hb.envelope Y) < (sum K).V.data.a Y → Bound (B:=A) K Y (exceptional (B:=A) hb Y (sum K).V)

theorem rational_iff_estimates : RationalPointTest ↔ ArithmeticEstimate ∧ EnvelopeEstimate := by
  constructor
  · intro h
    refine ⟨arithmetic_iff_estimate.mp (RationalSweep.rationalPointTest_iff_loss.mp h).1,?_⟩
    intro d q hq A hb z Y K _ _ _ _ _
    apply (of_finite (arith:=False) (h.finiteOptima q hq (sum K).V) Y).subset
    intro x hx
    exact ⟨hx.1.1,False.elim,(one_le_cutoff hb Y).trans hx.1.2.2⟩
  rintro ⟨ha,he⟩
  apply rational_iff.mpr
  refine ⟨arithmetic_iff.mp (arithmetic_iff_estimate.mpr ha),?_⟩
  intro d q hq A hb z Y K hd hK hn hf hg
  exact (he d q hq z Y K hd hK hn hf hg).nonDense (fun _ hx => hx.1.1)

end
end ZilberPink.Coordinates.PairProjector
