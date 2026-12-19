import ZilberPink.PointPolynomialDegree
import ZilberPink.PolynomialZilberPink

/-!
# An equivalent height-independent degree bound
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

/-- The least degree is finite for each height. The open issue is
a common bound as the cutoff varies, for each fixed system. -/
def PointDegreeBound : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0),
    let B := AffinePrincipal.obj p hp
    ∀ (W : WeightedVariation B.M 0) (z : B.X), W.V.FullMonodromyLie B.smooth z →
      4 ≤ W.r → (∀ x, W.V.monodromyDimension x = W.r) →
      0 < d → W.V.data.p (whole B.X) = d → (d : ℤ) < W.V.data.a (whole B.X) →
      ∃ D : ℕ, ∀ H : ℕ, AffinePrincipal.leastDegree p hp W.V H ≤ D

/-- Neither side is assumed as an axiom or proved without the other. -/
theorem analyticZilberPink_iff_degree : AnalyticZilberPink ↔ PointDegreeBound := by
  rw [analyticZilberPink_iff_polynomial]
  constructor
  · intro h d p hp B W z hf hr hm hd he ha
    obtain ⟨q,hq,hv⟩ := h d p hp W z hf hr hm hd he ha
    exact ⟨q.totalDegree,(AffinePrincipal.uniform_degree_iff p hp W.V _).mpr ⟨q,hq,le_rfl,hv⟩⟩
  intro h d p hp B W z hf hr hm hd he ha
  obtain ⟨D,hD⟩ := h d p hp W z hf hr hm hd he ha
  obtain ⟨q,hq,_,hv⟩ := (AffinePrincipal.uniform_degree_iff p hp W.V D).mp hD
  exact ⟨q,hq,hv⟩

end
end ZilberPink.Coordinates
