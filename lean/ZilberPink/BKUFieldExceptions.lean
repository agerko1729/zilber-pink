import ZilberPink.BKUFieldRoute
import ZilberPink.GradingProjectorOptima

/-!
# One denominator bound for points where the linear comparison is unavailable
-/

namespace ZilberPink.Coordinates.BKU

open Function Set Filter
open scoped Topology
noncomputable section

open DomainQuotient

open AffinePrincipal

/-- No chart is required at a point covered by the denominator bound.
The projector in the certificate need only give strict rank loss on Y.
It may differ from every projector tried in the linear comparison. -/
def ExceptionalDenominators (f : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (q : RationalPolynomial d) (hq : q ≠ 0),
    let B := obj (rationalMap d q) (rationalMap_ne hq)
    let hb := CMSweep.stable_open q hq
    ∀ (r : ℕ) (V : Variation B.M r), V ∈ B.movingRepresentatives r →
      ∀ Y : Subvariety B.X, ∃ N : ℕ,
        ∀ x ∈ PointExcess.drops False V Y (PointExcess.threshold f B r),
          ¬Chow.DefinedOverAlgebraics B.M.chow {x} →
          let c := sdim (hb.envelope (ZilberPink.point x)) + PointExcess.threshold f B r - 1
          V.pointOrbitRank x + c < V.data.a (whole B.X) →
            ¬FieldProjector.LiftLinear hb V x c → GradingProjector.Cert V x N (V.data.a Y - 1)

variable {f : ℕ → ℕ}

theorem ProjectorConsistency.exceptions (h : ProjectorConsistency f) : ExceptionalDenominators f := by
  intro d q hq B hb r V hv Y
  exact ⟨0,fun x _ hx ht hn => (hn (h d q hq r V hv x hx ht)).elim⟩

theorem exceptional_of_rational (h : RationalPointTest) : ExceptionalDenominators f := by
  intro d q hq B hb r V _ Y
  have hk : 0 < PointExcess.threshold f B r := by unfold PointExcess.threshold;omega
  obtain ⟨N,hN⟩ := GradingProjector.bound_of_finite (arith:=False) (h.finiteOptima q hq V) Y hk
  exact ⟨N,fun x hx _ _ _ => hN x hx⟩

theorem ExceptionalDenominators.nonDense (h : ExceptionalDenominators f) :
    CMSweep.MovingComparison (OwnEnvelope.NonDense f) := by
  intro d q hq B W z hF hr hn h₁ h₂ _ hp Y _
  let hb := CMSweep.stable_open q hq
  let k := PointExcess.threshold f B W.r
  have hk : 0 < k := by unfold k PointExcess.threshold;omega
  have hv : W.V ∈ B.movingTests W.r := ⟨W.weight,h₁,h₂,hp,hr,z,hF,hn⟩
  obtain ⟨V,hV,he⟩ := B.exists_eq_defect W.r hv
  obtain ⟨N,hN⟩ := h d q hq W.r V hV Y
  have ht : GradingProjector.Bound V Y (OwnEnvelope.drops hb W.V Y k) := by
    refine ⟨N,?_⟩
    rintro x ⟨hx,hy,ht⟩
    have ha : ¬Chow.DefinedOverAlgebraics B.M.chow {x} := by
      intro hh
      rw [OwnEnvelope.excess_of_defined hb W.V hh] at ht
      omega
    have hx' : W.V.pointOrbitRank x = V.pointOrbitRank x := by
      rw [← W.V.source_defect_point,← V.source_defect_point,he]
    rw [he,hx'] at hy
    rw [OwnEnvelope.excess,he,hx',Variation.source_defect_sdim] at ht
    let c := sdim (hb.envelope (ZilberPink.point x)) + k - 1
    have hE : V.pointOrbitRank x + c < V.data.a (hb.envelope (ZilberPink.point x)) := by
      unfold c
      omega
    exact hN x ⟨hx,False.elim,hy⟩ ha (hE.trans_le (V.domain_mono (le_whole _)))
      (fun hh => hE.not_ge hh.bound)
  exact ht.nonDense (fun _ hx => hx.1)

theorem rational_iff_exceptions (hf : PointExcess.SmallOnRays f) :
    RationalPointTest ↔ PairProjector.ArithmeticEstimate ∧ ExceptionalDenominators f :=
  ⟨fun h => ⟨PairProjector.arithmetic_iff_estimate.mp ((OwnEnvelope.rationalPointTest_iff hf).mp h).1,
    exceptional_of_rational h⟩,
    fun h => (OwnEnvelope.rationalPointTest_iff hf).mpr
      ⟨PairProjector.arithmetic_iff_estimate.mpr h.1,h.2.nonDense⟩⟩

/-- No assumption that the comparison succeeds at every point. -/
theorem iff_arithmetic_exceptions (traces : TubeModel.IntegralConjugateTraces)
    (hf : PointExcess.SmallOnRays f) :
    Conjecture ↔ PairProjector.ArithmeticEstimate ∧ ExceptionalDenominators f :=
  (conjecture_iff_analytic.trans
    (TubeModel.analyticZilberPink_iff_rational_of_integral_traces traces)).trans (rational_iff_exceptions hf)

end
end ZilberPink.Coordinates.BKU
