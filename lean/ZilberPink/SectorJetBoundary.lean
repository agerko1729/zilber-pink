import ZilberPink.SectorJetScale
import ZilberPink.MeasuredBoundary

/-!
# Boundary comparison by a finite jet test

An escaping sequence must admit comparison data
at some scale polynomial in the intermediate scale.
No horizontal graph lift is included in this test.
-/

namespace ZilberPink.Coordinates.ModelObj

open Filter Set Topology

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {A : Set B.X}

def EscapeTest (B : ModelObj) {r : ℕ} (V : Variation B.M r) (A : Set B.X)
    (T : Ultrafilter ℕ → (ℕ → Subvariety B.X) → Prop) : Prop :=
  ∀ (Z : ℕ → Subvariety B.X), (∀ a, Z a ∈ optima V.data.e (B.M.arithmeticInside A)) →
    (∀ a, a + 2 ≤ B.M.chartCost (Z a)) →
    ∀ (I : Ultrafilter ℕ), (I : Filter ℕ) ≤ atTop → ∀ (c : ℕ) (b : ℕ → B.X),
      (∀ᶠ a in (I : Filter ℕ),
        B.M.SeparatedTests (Z a) (V.bandScale (Z a)) ((V.bandScale (Z a) : ℝ)^c) (b a)) →
      ∀ x ∉ range B.regular_intoAmbient.onPoints,
        Tendsto (B.regular_intoAmbient.onPoints ∘ B.M.point ∘ b) (I : Filter ℕ) (𝓝 x) →
          T I Z


theorem escapeTest_of_compact (hk : IsCompact (B.M.value ⁻¹' A))
    (T : Ultrafilter ℕ → (ℕ → Subvariety B.X) → Prop) : B.EscapeTest V A T := by
  intro Z hz _ I _ c b hb x hx ht
  apply False.elim
  apply hx
  have he : ∀ᶠ a in (I : Filter ℕ), (B.regular_intoAmbient.onPoints ∘ B.M.point ∘ b) a ∈
      B.regular_intoAmbient.onPoints '' (B.M.value ⁻¹' A) :=
    hb.mono fun a ha => ⟨B.M.point (b a),(hz a).1.1 ha.1,rfl⟩
  exact image_subset_range _ _ ((hk.image B.regular_intoAmbient.onPoints.continuous).isClosed.mem_of_tendsto ht he)

theorem EscapeTest.sectorJets (h : B.EscapeTest V A V.HasMeasuredSectorJets) :
    B.EscapeTest V A V.HasSectorJets :=
  fun Z hz hc I hi c b hb x hx ht => (h Z hz hc I hi c b hb x hx ht).sectorJets B.smooth (V.tendsto_bandScale hi hc)

variable (hB : B.M.StableOverAlgebraics) (hA : Chow.DefinedOverAlgebraics B.M.chow A)
include hB hA

theorem EscapeTest.stayInside (h : B.EscapeTest V A V.HasSectorJets) : V.BandSamplesStayInside A := by
  apply BandBoundaryComparison.stayInside hB hA
  intro Z hz hc I hi c b hb x hx ht
  exact (Variation.no_sectorJets_of_optimal B.smooth hB hA hi hz hc (h Z hz hc I hi c b hb x hx ht)).elim

theorem finite_descent_of_sector_jets (hd : V.HasDescentJets A) (hj : V.HasBandInterior A)
    (hb : B.EscapeTest V A V.HasSectorJets) :
    (optima V.data.e (inside A)).Finite ∧
      ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) :=
  finite_descent_of_band_tests hB hA hd hj (hb.stayInside hB hA)

theorem finite_descent_of_sector_measurements (hj : V.HasScaledMeasurements A)
    (hb : B.EscapeTest V A V.HasMeasuredSectorJets) :
    (optima V.data.e (inside A)).Finite ∧
      ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) :=
  finite_descent_of_scaled_measurements hB hA hj (hb.sectorJets.stayInside hB hA)

end ZilberPink.Coordinates.ModelObj
