import ZilberPink.RiemannMomentExistence
import ZilberPink.AALCurveProjection

/-!
# An arithmetic model for every connected finite cover of a line with algebraic punctures
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
open Coordinates Characters.Equation
variable {Ω : Type} [TopologicalSpace Ω] {P : Finset ℂ} {π : Ω → punctured P} [T2Space Ω] [ConnectedSpace Ω]
    {S : Sheets π} {n : ℕ} {F : S.CoordinatesOn n}

theorem Model.IsArithmetic.stable (h : (Model.of F).IsArithmetic) : F.model.StableOverAlgebraics := by
  intro σ x
  obtain ⟨y,hy⟩ := h σ (F.origin x)
  let z := F.model.value (F.points y)
  have he : F.model.chart 0 z = σ ∘ F.model.chart 0 x := by
    rw [F.chart_points,F.chart]
    funext i
    cases i using Fin.cases with
    | zero => exact (map_one σ).symm
    | succ j => exact congrFun hy j
  have ha : F.model.rep z 0 ≠ 0 := Principal.nonzero _ _ z
  have hb : σ (F.model.rep x 0) ≠ 0 := (map_ne_zero σ).mpr (Principal.nonzero _ _ x)
  refine ⟨z,F.model.rep z 0 / σ (F.model.rep x 0),div_ne_zero ha hb,funext fun i => ?_⟩
  have he' := congrFun he i
  simp only [ProjectiveModel.chart,Function.comp_apply,map_div₀] at he'
  change _ = (F.model.rep z 0 / σ (F.model.rep x 0)) * σ (F.model.rep x i)
  rw [div_mul_eq_mul_div,eq_div_iff hb,mul_comm (F.model.rep z 0)]
  exact (div_eq_div_iff ha hb).mp he'

private theorem variable_algebraic {m : ℕ} (k : Fin m) :
    PrimeChart.ArithmeticProjection.Algebraic (MvPolynomial.X k) := by
  intro u
  rw [MvPolynomial.coeff_X']
  split
  · exact isAlgebraic_one
  exact isAlgebraic_zero

theorem exists_arithmetic_curve (hc : IsCoveringMap π)
    (t : punctured P) (hf : (π ⁻¹' {t}).Finite) (h : ∀ z ∈ P, IsAlgebraic ℚ z) :
    ∃ (B : ModelObj) (D : B.M.CurveProjection P) (e : Ω ≃ₜ B.M.Points),
      D.Arithmetic ∧ B.M.SmoothOfDim 1 ∧ ∀ x, D.regular.onPoints (e x) = AffineLine.classicalLine P (π x) := by
  obtain ⟨S⟩ := exists_sheets hc t hf
  obtain ⟨n,F,hF,_⟩ := S.exists_arithmetic_coordinates h
  exact ⟨F.curve,F.projection,F.points,⟨hF.stable,h,variable_algebraic (Fin.succ 0)⟩,
    F.projection.smooth,F.projection_eq⟩

end
end ZilberPink.RiemannCover
