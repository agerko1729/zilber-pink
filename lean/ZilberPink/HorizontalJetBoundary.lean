import ZilberPink.ABHBoundary

/-!
# Boundary comparison restricted to optimal arithmetic members
-/

namespace ZilberPink.Coordinates.ModelObj

open Filter Set Topology

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {A : Set B.X}

def OptimalBoundaryComparison (B : ModelObj) {r : ℕ} (V : Variation B.M r) (A : Set B.X) : Prop :=
  ∀ (Z : ℕ → Subvariety B.X), (∀ a, Z a ∈ optima V.data.e (B.M.arithmeticInside A)) →
    (∀ a, a + 2 ≤ B.M.chartCost (Z a)) →
    ∀ (I : Ultrafilter ℕ), (I : Filter ℕ) ≤ atTop → ∀ (c : ℕ) (b : ℕ → B.X),
      (∀ᶠ a in (I : Filter ℕ),
        B.M.SeparatedTests (Z a) (V.intrinsicScale (Z a)) ((V.intrinsicScale (Z a) : ℝ)^c) (b a)) →
      ∀ x ∉ range B.regular_intoAmbient.onPoints,
        Tendsto (B.regular_intoAmbient.onPoints ∘ B.M.point ∘ b) (I : Filter ℕ) (𝓝 x) →
          V.HasAffineWithinPower I Z

theorem BoundaryComparison.optimal (h : B.BoundaryComparison V A) : B.OptimalBoundaryComparison V A :=
  fun Z hz => h Z (fun a => (hz a).1)

theorem optimalBoundaryComparison_of_compact (hk : IsCompact (B.M.value ⁻¹' A)) :
    B.OptimalBoundaryComparison V A := (B.boundaryComparison_of_compact V A hk).optimal

theorem optimalBoundaryComparison_of_finite (hf : (optima V.data.e (B.M.arithmeticInside A)).Finite) :
    B.OptimalBoundaryComparison V A := by
  obtain ⟨N,hN⟩ := (hf.image B.M.chartCost).bddAbove
  intro Z hz hc
  have h := (hc N).trans (hN (mem_image_of_mem _ (hz N)))
  omega

end ZilberPink.Coordinates.ModelObj
