import ZilberPink.RiemannModelCurve
import ZilberPink.RiemannCoverSeparator

/-!
# Algebraization of a finite connected cover of a punctured complex line
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
open Coordinates
variable {Ω : Type} [TopologicalSpace Ω] {P : Finset ℂ} {π : Ω → punctured P} [T2Space Ω]

theorem Sheets.separators (S : Sheets π) : S.HasSeparators := by
  intro x
  obtain ⟨f,C,N,hg,hb,hx,h⟩ := exists_separator S.cover x
  exact ⟨f,⟨hg,Grows.of_bound hb⟩,hx,h⟩

/-- The number of punctures and the covering degree are arbitrary. -/
theorem exists_algebraic_curve [ConnectedSpace Ω] (hc : IsCoveringMap π)
    (t : punctured P) (hf : (π ⁻¹' {t}).Finite) :
    ∃ (B : ModelObj) (D : B.M.CurveProjection P) (e : Ω ≃ₜ B.M.Points),
      B.M.SmoothOfDim 1 ∧ ∀ x, D.regular.onPoints (e x) = AffineLine.classicalLine P (π x) := by
  obtain ⟨S⟩ := exists_sheets hc t hf
  obtain ⟨n,⟨F⟩⟩ := S.exists_coordinates S.separators
  exact ⟨F.curve,F.projection,F.points,F.projection.smooth,F.projection_eq⟩

end
end ZilberPink.RiemannCover
