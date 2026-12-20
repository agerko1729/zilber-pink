import ZilberPink.BKUFieldAllowance
import ZilberPink.BKURealizations
import ZilberPink.OwnEnvelopeRank
import ZilberPink.PairProjectorRational

/-!
# A sufficient condition using linear period relations at transcendental points
-/

namespace ZilberPink.Coordinates.BKU

open Function Set Filter
open scoped Topology
noncomputable section

open DomainQuotient

open AffinePrincipal

/-- A sufficient condition, still open. Only the finitely many chosen
moving representatives per rational base and rank are tested. The
allowance uses the dimension of the point's arithmetic envelope plus
the error prescribed by f. -/
def ProjectorConsistency (f : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (q : RationalPolynomial d) (hq : q ≠ 0),
    let B := obj (rationalMap d q) (rationalMap_ne hq)
    let hb := CMSweep.stable_open q hq
    ∀ (r : ℕ) (V : Variation B.M r), V ∈ B.movingRepresentatives r → ∀ x : B.X,
      ¬Chow.DefinedOverAlgebraics B.M.chow {x} →
      let c := sdim (hb.envelope (ZilberPink.point x)) + PointExcess.threshold f B r - 1
      V.pointOrbitRank x + c < V.data.a (whole B.X) → FieldProjector.LiftLinear hb V x c

variable {f : ℕ → ℕ}

theorem ProjectorConsistency.pointBound (h : ProjectorConsistency f) :
    CMSweep.MovingComparison (OwnEnvelope.PointBound f) := by
  intro d q hq B W z hF hr hn h₁ h₂ _ hp _ x
  let hb := CMSweep.stable_open q hq
  have hv : W.V ∈ B.movingTests W.r := ⟨W.weight,h₁,h₂,hp,hr,z,hF,hn⟩
  obtain ⟨V,hV,he⟩ := B.exists_eq_defect W.r hv
  have eq : OwnEnvelope.excess hb W.V x = OwnEnvelope.excess hb V x := by
    unfold OwnEnvelope.excess
    rw [← W.V.source_defect_point,← V.source_defect_point,he]
  rw [eq]
  change OwnEnvelope.excess hb V x < PointExcess.threshold f B W.r
  by_cases ha : Chow.DefinedOverAlgebraics B.M.chow {x}
  · rw [OwnEnvelope.excess_of_defined hb V ha]
    unfold PointExcess.threshold
    omega
  let c := sdim (hb.envelope (ZilberPink.point x)) + PointExcess.threshold f B W.r - 1
  have ht : V.data.a (hb.envelope (ZilberPink.point x)) ≤ V.pointOrbitRank x + c := by
    by_cases ha' : V.pointOrbitRank x + c < V.data.a (whole B.X)
    · exact (h d q hq W.r V hV x ha ha').bound
    exact (V.domain_mono (le_whole _)).trans (le_of_not_gt ha')
  rw [OwnEnvelope.excess,Variation.source_defect_sdim]
  unfold c at ht
  omega

theorem rational_iff_of_consistency (hf : PointExcess.SmallOnRays f) (h : ProjectorConsistency f) :
    RationalPointTest ↔ PairProjector.ArithmeticEstimate :=
  ⟨fun ht => PairProjector.arithmetic_iff_estimate.mp ((OwnEnvelope.rationalPointTest_iff hf).mp ht).1,
    fun ha => OwnEnvelope.of_pointBound hf (PairProjector.arithmetic_iff_estimate.mpr ha) h.pointBound⟩

/-- Neither input nor the arithmetic denominator estimate is assumed
as a global axiom. Each would need its own proof to finish this route. -/
theorem iff_arithmetic_of_consistency (traces : TubeModel.IntegralConjugateTraces)
    (hf : PointExcess.SmallOnRays f) (h : ProjectorConsistency f) :
    Conjecture ↔ PairProjector.ArithmeticEstimate :=
  (conjecture_iff_analytic.trans
    (TubeModel.analyticZilberPink_iff_rational_of_integral_traces traces)).trans (rational_iff_of_consistency hf h)

theorem iff_arithmetic_of_realizations_consistency (realizations : RemainingRealizations)
    (hf : PointExcess.SmallOnRays f) (h : ProjectorConsistency f) :
    Conjecture ↔ PairProjector.ArithmeticEstimate :=
  (iff_rational_of_realizations realizations).trans (rational_iff_of_consistency hf h)

end
end ZilberPink.Coordinates.BKU
