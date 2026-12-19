import ZilberPink.ResolvedHeight
import ZilberPink.CurvePowerSectors
import ZilberPink.HorizontalJetHeight

/-!
# Height and measurement comparisons with no boundary atlas hypothesis

The equivalences on stable models include noncompact ones. The sector
estimate yields generic references at bounded depth for separated samples.
-/

namespace ZilberPink.Coordinates

open Set Filter Tensor
noncomputable section

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r)

theorem optimalHeightBound_iff_marked (hs : M.Smooth) (hM : M.StableOverAlgebraics) (x : X) (A : Set X) :
    V.OptimalHeightBound A ↔ ∃ N : ℕ, ∀ Z ∈ optima V.data.e (M.arithmeticInside A),
      ∃ s : V.GenericMark x Z, s.height ≤ (2 + M.chartCost Z)^N :=
  V.polynomial_height_iff_marked_on hs hM x _ (fun _ hZ => hZ.1.2)

theorem hasHeightComparison_iff_intrinsic (hs : M.Smooth) (hM : M.StableOverAlgebraics) :
    V.HasHeightComparison ↔ ∃ N : ℕ, ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      V.intrinsicHeight Z ≤ (2 + M.chartCost Z)^N := by
  obtain ⟨C,hC⟩ := M.hasBoundaryAtlas
  rw [V.hasHeightComparison_iff_detection,V.hasHeightDetection_iff_localGroup,
    V.hasLocalGroupDetection_iff_boundary hs hM C hC]

theorem measurementEstimates_iff_comparison (hs : M.Smooth) (hM : M.StableOverAlgebraics) :
    V.MeasurementEstimates ↔ V.HasHeightComparison ∧ V.MeasuredPatches :=
  ⟨fun h => ⟨(V.hasHeightComparison_iff_intrinsic hs hM).mpr h.height,h.patch⟩,
    fun h => ⟨h.1.polynomial hs,h.2⟩⟩

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {y : ℕ → X} {c : ℕ}

theorem sector_references (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (x : X) (hu : Tendsto u (I : Filter ℕ) atTop)
    (hy : ∀ᶠ a in (I : Filter ℕ), M.SeparatedTests (Z a) (u a) ((u a:ℝ)^c) (y a))
    (hi : ∀ᶠ a in (I : Filter ℕ), V.intrinsicHeight (Z a) ≤ u a) :
    ∃ (D : M.BoundaryChart) (S : HolomorphicSector M x D.K D.k) (R : ℝ) (d : ℕ)
      (p : ℕ → D.K) (z : ℕ → Vec D.k) (γ : ∀ a, Path (M.point (y a)) (M.point x)), 0 ≤ R ∧ 0 < d ∧
        ∀ᶠ a in (I : Filter ℕ), y a ∈ D.covered ∧ S.lift (p a,z a) = ⟨M.point (y a),.mk (γ a).symm⟩ ∧
          (∀ i, 1 ≤ (z a i).im ∧ |(z a i).re| ≤ R) ∧ 1+‖z a‖ ≤ (u a:ℝ)^(c+1) ∧
          ∃ (H : Mat r) (hH : Polarized V.weight V.label (V.Q x) H),
            pointBasisHeight V.weight V.label H ≤ (u a)^d ∧
            Filtered.rank (parabolicSpace V.label H)
              (lieSpace (rational_pointGroup V.weight V.label H hH.basis)) = V.data.a (Z a) ∧
            (V.transportedFrame (γ a)).val ∈ orbitFrames V.label (realIdentityGroup (pointGroup V.weight V.label H)) H :=
  V.sector_references_of_atlas hs hM M.hasBoundaryAtlas x hu hy hi

end Variation

theorem ModelObj.comparedPowers_iff_measured (B : ModelObj) {w : ℤ} (W : WeightedVariation B.M w)
    (hB : B.M.StableOverAlgebraics) : B.ComparedPowers W ↔ B.MeasuredPowers W :=
  B.comparedPowers_iff_measured_of_boundary W hB (fun _ => ProjectiveModel.hasBoundaryAtlas _)

end
end ZilberPink.Coordinates
