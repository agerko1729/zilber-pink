import ZilberPink.ABRAuxiliary
import ZilberPink.ABMBoundary

/-!
# Zilber–Pink from a measurement hypothesis

The substitution for the jet bound involves finite bands.
The construction of the required arithmetic measurements,
section and height estimates, and sector germs remains open.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}

namespace Variation

/-- Arithmetic hypotheses on the model and its interior
patches. Measurements are only requested on representatives
satisfying group containment. -/
structure MeasurementEstimates (V : Variation M r) : Prop where
  height : ∃ N : ℕ, ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
    V.intrinsicHeight Z ≤ (2 + M.chartCost Z)^N
  patch : ∀ x : X, ∃ (d : ℕ) (L : M.ImmersedPlot (whole X) x d) (D : V.ArithmeticPatch L),
    ∀ (I : Ultrafilter ℕ) (u : ℕ → ℕ), (I : Filter ℕ) ≤ atTop → Tendsto u (I : Filter ℕ) atTop →
      ∀ h : ℝ, ∃ g : ℝ, h < g ∧ D.HasSmallSections I u g ∧
        ∀ y : ℕ → X, Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) → ∀ z (P : D.Representative I u g y z),
          P.Contained → P.HasMeasurements

theorem MeasurementEstimates.jetEstimates {V : Variation M r} (h : V.MeasurementEstimates)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) : V.JetEstimates := by
  refine ⟨h.height,fun x => ?_⟩
  obtain ⟨N,hN⟩ := h.height
  have hh := (V.hasIntrinsicEstimate_iff_polynomial Set.univ).mpr ⟨N,fun Z _ => hN Z⟩
  obtain ⟨d,L,D,hp⟩ := h.patch x
  refine ⟨d,L,D,fun I u hi hu b => ?_⟩
  obtain ⟨g,hg,hf,hr⟩ := hp I u hi hu (max 0 b)
  have ht : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop := ⟨(le_max_left _ _).trans hg.le,hu⟩
  refine ⟨g,(le_max_right _ _).trans_lt hg,hf,fun y hy => ?_⟩
  obtain ⟨z,⟨P⟩⟩ := D.exists_representative hM ht hy
  have he := D.lowDetectorSection_of_small hs hM ht hy P.close P.gap P.N P.B hh hf
  have hc := D.containment_of_lowSection hM ht hy P.close P.gap P.N P.B he
  exact P.jetBounds_of_measurements hs hM ht hy hc (hr y hy z P hc)

end Variation

/-- All three arguments are unproved in general. -/
theorem arithmeticFiniteness_of_measurements
    (hr : FullLieRepresentability) (hg : NoncompactGeometry)
    (he : ∀ (B : ModelObj), B.M.StableOverAlgebraics → ∀ (W : WeightedVariation B.M 0) (z : B.X),
      W.V.FullMonodromyLie B.smooth z → 4 ≤ W.r → 2 ≤ W.V.data.a (whole B.X) →
        W.V.MeasurementEstimates ∧ (¬B.M.ClassicallyCompact → B.SectorComparison W.V Set.univ)) :
    ArithmeticFiniteness := by
  apply arithmeticFiniteness_of_sectors hr hg
  intro B hB W z hw hk hd
  obtain ⟨hi,hb⟩ := he B hB W z hw hk hd
  exact ⟨hi.jetEstimates B.smooth hB,hb⟩

end ZilberPink.Coordinates
