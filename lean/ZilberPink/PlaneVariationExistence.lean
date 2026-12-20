import ZilberPink.PlaneBundleExistence
import ZilberPink.PlaneVariationFuchsian
import ZilberPink.PlaneVariationAdapted
import ZilberPink.ACXRealization

/-! A regular differential system with constant filtration on the punctured affine line. -/

namespace ZilberPink.Coordinates

open Matrix PlaneVariation
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {f : ℂ → X}

theorem Variation.exists_adapted_global (V : Variation M d) (hf : Curve M P f) :
    ∃ F : Global V hf, F.Adapted := by
  obtain ⟨F⟩ := (V.planeAtlas hf).exists_frame
  exact Global.exists_adapted F

namespace PlaneVariation.Global

variable {V : Variation (AffineLine.model P) d} (F : Global V (line_curve P))

theorem filtration (x : AffineLine.Space P) (p : ℤ) :
    F.realization.filtration x p = step V.label (F.H (AffineLine.coord x)) p := by
  change (F.C x (AffineLine.coord x)).mulVec '' step V.label (V.H x x) p = _
  have h : F.C x (AffineLine.coord x) = (F.F (AffineLine.coord x))⁻¹ := by
    simpa only [line_coord] using F.C_self (AffineLine.coord x)
  rw [H,h,line_coord]
  exact (columnSpace_mul ..).symm

theorem adapted_filtration (hF : F.Adapted) (x : AffineLine.Space P) (p : ℤ) :
    F.realization.filtration x p = step V.label 1 p := by
  rw [F.filtration,hF _ (AffineLine.coord_notMem x)]

end PlaneVariation.Global

theorem Variation.exists_regular_realization (V : Variation (AffineLine.model P) d) :
    ∃ (A : ℂ → Mat d) (C : Fuchsian.Realization V A),
      Fuchsian.Regular P A ∧ Fuchsian.LogarithmicEnds P A ∧
        ∀ x p, C.filtration x p = step V.label 1 p := by
  obtain ⟨F,hF⟩ := V.exists_adapted_global (line_curve P)
  exact ⟨F.connection,F.realization,F.regular,F.logarithmicEnds,F.adapted_filtration hF⟩

end
end ZilberPink.Coordinates
