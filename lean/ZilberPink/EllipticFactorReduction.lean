import ZilberPink.EllipticFactorTransfer
import ZilberPink.EllipticFactorLine
import ZilberPink.EllipticFactorProduct

/-!
# Testing all regular elliptic families on one model
-/

namespace ZilberPink.Legendre.Factors

open Set Coordinates AffineLine
noncomputable section

theorem regularParametersFinite_iff_line : RegularParametersFinite ↔ line.OrdinaryPowerFinite standard :=
  ⟨standardParameters.ordinaryPowerFinite stable_line (fun _ => line.M.regular_id),
    standardParameters.regularParametersFinite stable_line line.M.regular_id (fun _ _ => rfl)⟩

theorem regularParametersFinite_iff_square :
    RegularParametersFinite ↔ PeriodSquare.plane.OrdinaryPowerFinite PeriodSquare.weightedPair := by
  let P : Parameters PeriodSquare.weightedPair (values PeriodSquare.axes) :=
    PeriodSquare.values_axes.symm ▸ PeriodSquare.factors
  let g : Space twice → PeriodSquare.Plane := fun x => ⟨x,x⟩
  have hg : line.M.RegularInCharts PeriodSquare.M g := line.M.regular_id.segreMk line.M.regular_id
  have he (x : Space twice) (i : Fin 2) : PeriodSquare.axes i (g x) = x := by fin_cases i <;> rfl
  exact ⟨P.ordinaryPowerFinite PeriodSquare.stable_plane PeriodSquare.regular_axes,
    P.regularParametersFinite PeriodSquare.stable_plane hg he⟩

theorem regularParametersFinite_iff_defined :
    RegularParametersFinite ↔ ∀ k : ℕ, (ModelObj.origin.joint line standard k).V.ArithmeticOptimaDescend := by
  rw [regularParametersFinite_iff_line]
  refine ⟨fun h k A hA => ⟨h k A hA,?_⟩,fun h k A hA => (h k A hA).1⟩
  exact fun _ hY => standard_power_optimum_defined ModelObj.origin k ModelObj.origin_stable hA hY

theorem RegularParametersFinite.system (h : RegularParametersFinite) {S : ModelObj} {k : ℕ}
    (A : Fin k → Parameter S.M) (f : Fin k → S.X → Space twice)
    (hf : ∀ i, S.M.RegularInCharts line.M (f i)) (he : ∀ x i, (A i).f x = coord (f i x)) :
    (system (fun i => (A i).charts)).V.FiniteOptima := by
  have hr : (fun x i => (A i).f x) = values f := funext fun x => funext (he x)
  exact h S _ _ _ hf (hr ▸ ofParameters A)

end
end ZilberPink.Legendre.Factors
