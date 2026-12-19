import ZilberPink.ABMMotion
import ZilberPink.ABJCondition

/-!
# A sufficient sector hypothesis for projective boundary limits

The sector hypothesis concerns the sample and chart germs.
It includes no height, rank or orbit condition on any
generic reference group.
-/

namespace ZilberPink.Coordinates

namespace ModelObj

open Filter Set Topology

variable (B : ModelObj) {r : ℕ} (V : Variation B.M r) (A : Set B.X)

def SectorComparison : Prop :=
  ∀ (Z : ℕ → Subvariety B.X), (∀ a, Z a ∈ B.M.arithmeticInside A) →
    (∀ a, a + 2 ≤ B.M.chartCost (Z a)) →
    ∀ (I : Ultrafilter ℕ), (I : Filter ℕ) ≤ atTop → ∀ (c : ℕ) (b : ℕ → B.X),
      (∀ᶠ a in (I : Filter ℕ),
        B.M.SeparatedTests (Z a) (V.intrinsicScale (Z a)) ((V.intrinsicScale (Z a) : ℝ)^c) (b a)) →
      ∀ x ∉ range B.regular_intoAmbient.onPoints,
        Tendsto (B.regular_intoAmbient.onPoints ∘ B.M.point ∘ b) (I : Filter ℕ) (𝓝 x) →
          V.HasSectorGerms I Z b c

variable {B V A}

theorem SectorComparison.boundary (h : B.SectorComparison V A) : B.BoundaryComparison V A :=
  fun Z hz hc I hi c b hb x hx ht =>
    (h Z hz hc I hi c b hb x hx ht).affineWithinPower B.smooth (V.tendsto_intrinsicScale hi hc) hb

end ModelObj

/-- Conditional reduction with affine sector germs at
boundary limits. Their existence remains open. -/
theorem arithmeticFiniteness_of_sectors
    (hr : FullLieRepresentability) (hg : NoncompactGeometry)
    (he : ∀ (B : ModelObj), B.M.StableOverAlgebraics → ∀ (W : WeightedVariation B.M 0) (z : B.X),
      W.V.FullMonodromyLie B.smooth z → 4 ≤ W.r → 2 ≤ W.V.data.a (whole B.X) →
        W.V.JetEstimates ∧ (¬B.M.ClassicallyCompact → B.SectorComparison W.V Set.univ)) :
    ArithmeticFiniteness := by
  apply arithmeticFiniteness_of_jetEstimates hr _ hg
  intro B hB W z hw hk hd
  obtain ⟨hi,hb⟩ := he B hB W z hw hk hd
  exact ⟨hi,fun h => (hb h).boundary⟩

end ZilberPink.Coordinates
