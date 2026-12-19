import ZilberPink.EllipticFactorExternal
import ZilberPink.ArithmeticLine

/-!
# Arbitrary finite products of the twice-punctured elliptic line
-/

namespace ZilberPink.Legendre.Factors

open Coordinates Set AffineLine
noncomputable section

def standard : WeightedVariation line.M 1 := elliptic usual.charts

def axis (_ : Fin 1) : line.X → Space twice := id

def standardParameters : Parameters standard (values axis) where
  avoids x _ := coord_notMem x
  factors x := by
    have he : periods (values axis x) = fun _ => usual.charts.value x x := by
      funext i
      change (Patch.pick (coord x)).value (coord x) = (Patch.pick (coord x-0)).value (coord x-0)
      rw [sub_zero]
    rw [he]
    exact Decomposition.single (usual.charts.pos x x (usual.charts.covers x))

private theorem regular_axis (i : Fin 1) : line.M.RegularInCharts line.M (axis i) := line.M.regular_id

private theorem injective_axis : Function.Injective (values axis) :=
  fun _ _ h => coord_injective (congrFun h 0)

private theorem size_axis : sdim (whole line.X) = Nat.card (Fin 1) := by
  rw [Nat.card_fin]
  exact sdim_whole twice

theorem stable_line : line.M.StableOverAlgebraics := by
  apply stable_of_algebraic
  intro z hz
  simp only [twice,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact isAlgebraic_zero
  exact isAlgebraic_one

theorem values_axis_act (σ : ArithmeticAut) (x : line.X) : values axis (stable_line.act σ x) = σ ∘ values axis x := by
  have he := (stable_line.chart_act σ (x := x) (j := 0) (by simp [line])).2
  funext i
  change coord (stable_line.act σ x) = σ (coord x)
  simpa [line] using congrFun he 1

variable (D : ModelObj) (k : ℕ)

theorem standard_power_domain : (D.joint line standard k).V.data.a (whole (D.power line k).X) = k := by
  rw [standardParameters.power_domain D line k regular_axis injective_axis size_axis,
    Nat.card_prod,Nat.card_fin,Nat.card_fin,mul_one]

theorem standard_power_special_iff_dimension (Y : Subvariety (D.power line k).X) :
    Y ∈ (D.joint line standard k).V.data.special ↔
      sdim Y = sdim (whole D.X) + (D.joint line standard k).V.data.a Y :=
  standardParameters.power_special_iff_dimension D line k regular_axis injective_axis size_axis Y

theorem standard_power_special_iff_pattern (Y : Subvariety (D.power line k).X) :
    Y ∈ (D.joint line standard k).V.data.special ↔
      ∃ u, Pattern (externalMap D line axis k) Y u ∧ sdim Y = sdim (whole D.X) + (parameterClasses u).ncard :=
  standardParameters.power_special_iff_pattern D line k regular_axis injective_axis size_axis Y

variable (hD : D.M.StableOverAlgebraics) {Y : Subvariety (D.power line k).X}
include hD

theorem standard_power_special_defined (hY : Y ∈ (D.joint line standard k).V.data.special) :
    Chow.DefinedOverAlgebraics (D.power line k).M.chow (Y : Set (D.power line k).X) :=
  standardParameters.power_special_defined D line hD stable_line values_axis_act k hY

theorem standard_power_optimum_defined {A : Set (D.power line k).X}
    (hA : Chow.DefinedOverAlgebraics (D.power line k).M.chow A)
    (hY : Y ∈ optima (D.joint line standard k).V.data.e (inside A)) :
    Chow.DefinedOverAlgebraics (D.power line k).M.chow (Y : Set (D.power line k).X) :=
  standardParameters.power_optimum_defined D line hD stable_line values_axis_act k hA hY

end
end ZilberPink.Legendre.Factors
