import ZilberPink.EllipticFactorSquare
import ZilberPink.EllipticFactorExternal

/-!
# Special subvarieties of powers of the Legendre square
-/

namespace ZilberPink.Legendre.PeriodSquare

open Set Coordinates AffineLine
noncomputable section

def axes (i : Fin 2) (x : Plane) : Space twice := ![x.fst,x.snd] i

theorem values_axes : Factors.values axes = coords := by
  funext x i
  fin_cases i <;> rfl

theorem regular_axes (i : Fin 2) : M.RegularInCharts L (axes i) := by
  fin_cases i
  · exact L.regular_fst L
  exact L.regular_snd L

theorem injective_axes : Function.Injective (Factors.values axes) := fun _ _ h =>
  ProjectiveModel.Product.ext (coord_injective (congrFun h 0)) (coord_injective (congrFun h 1))

private theorem size_axes : sdim (whole plane.X) = Nat.card (Fin 2) := by
  rw [Nat.card_fin]
  exact dim_plane

private def axisFactors : Factors.Parameters weightedPair (Factors.values axes) := values_axes.symm ▸ factors

variable (D : ModelObj) (k : ℕ)

theorem power_domain : (D.joint plane weightedPair k).V.data.a (whole (D.power plane k).X) = k * 2 := by
  rw [axisFactors.power_domain D plane k regular_axes injective_axes size_axes,
    Nat.card_prod,Nat.card_fin,Nat.card_fin,Nat.cast_mul,Nat.cast_ofNat]

theorem power_special_iff_dimension (Y : Subvariety (D.power plane k).X) :
    Y ∈ (D.joint plane weightedPair k).V.data.special ↔
      sdim Y = sdim (whole D.X) + (D.joint plane weightedPair k).V.data.a Y :=
  axisFactors.power_special_iff_dimension D plane k regular_axes injective_axes size_axes Y

theorem power_special_iff_pattern (Y : Subvariety (D.power plane k).X) :
    Y ∈ (D.joint plane weightedPair k).V.data.special ↔
      ∃ u, Factors.Pattern (Factors.externalMap D plane axes k) Y u ∧
        sdim Y = sdim (whole D.X) + (Factors.parameterClasses u).ncard :=
  axisFactors.power_special_iff_pattern D plane k regular_axes injective_axes size_axes Y

end
end ZilberPink.Legendre.PeriodSquare
