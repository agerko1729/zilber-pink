import ZilberPink.OwnEnvelopeComparison
import ZilberPink.ZORank

/-!
# A period comparison only at a singleton

A flag relation and a lower bound up to an additive error
for the filtered rank of the marking suffice. No source
directions are needed at a singleton.
-/

namespace ZilberPink.Coordinates.OwnEnvelope

open Set
noncomputable section
variable {B : ModelObj} {r : ℕ} (hb : B.M.StableOverAlgebraics) (V : Variation B.M r)
    {x : B.X}

theorem excess_le_marking_loss (q : V.MarkedGraph (hb.envelope (point x))) (h : q.FlagBound (point x)) :
    excess hb V x ≤ V.data.a (hb.envelope (point x)) - q.markingRank := by
  have hz := B.point_dim x
  have he : (Order.height (point x)).toNat = 0 := by unfold sdim at hz;omega
  have hd : q.Directions (Order.height (point x)).toNat := by
    rw [he]
    exact ⟨Fin.elim0,linearIndependent_empty_type,fun i => i.elim0⟩
  have hh := q.markingRank_bound hd h
  rw [V.domain_point,hz] at hh
  rw [excess,Variation.source_defect_sdim]
  omega

theorem excess_of_ordinary (q : V.MarkedGraph (hb.envelope (point x))) (h : q.OrdinaryInput (point x)) :
    excess hb V x ≤ 0 := by
  obtain ⟨P⟩ := q.ordinary B.smooth.2 hb h
  have ht := Variation.ComparisonGerm.rank V P B.smooth.1
  unfold RankEstimate at ht
  rw [B.point_dim,V.domain_point] at ht
  rw [excess,Variation.source_defect_sdim]
  omega

theorem excess_of_arithmetic_specials (h : V.ArithmeticSpecials) :
    excess hb V x = -sdim (hb.envelope (point x)) := by
  rw [excess,Variation.source_defect_sdim,h.domain_envelope hb,V.domain_point]
  omega

theorem excess_of_relation (q : V.MarkedGraph (hb.envelope (point x)))
    (he : q.base 0 = x) (hf : RelationsPersist q.flagFrame) :
    excess hb V x ≤ V.data.a (hb.envelope (point x)) - q.markingRank :=
  excess_le_marking_loss hb V q (q.flagBound_of_generic he hf)

/-- A sufficient test with no quantification over complex subvarieties. -/
def PointBound (f : ℕ → ℕ) (h : B.M.StableOverAlgebraics) (W : Variation B.M r) : Prop :=
  W.data.p (whole B.X) = sdim (whole B.X) → ∀ y, excess h W y < PointExcess.threshold f B r

theorem of_pointBound {f : ℕ → ℕ} (hf : PointExcess.SmallOnRays f) (h : RationalSweep.ArithmeticTest)
    (hp : CMSweep.MovingComparison (PointBound f)) : RationalPointTest := by
  apply (rationalPointTest_iff hf).mpr
  refine ⟨h,?_⟩
  intro d q hq A W z hF hR hI h₁ h₂ h₃ h₄ Y hy
  have ht := hp d q hq W z hF hR hI h₁ h₂ h₃ h₄ hy.1
  have he : drops (CMSweep.stable_open q hq) W.V Y (PointExcess.threshold f A W.r) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx => (ht x).not_ge hx.2.2
  rw [he,closure_empty]
  exact fun hh => Y.isIrreducible.1.ne_empty (subset_empty_iff.mp hh)

end
end ZilberPink.Coordinates.OwnEnvelope
