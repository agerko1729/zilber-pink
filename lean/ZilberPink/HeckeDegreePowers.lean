import ZilberPink.HeckeDegreeSpecial
import ZilberPink.CMHeightOptimal
import ZilberPink.EllipticFactorProduct

/-!
# Arithmetic height on every external Legendre power

Special subvarieties have polynomial height in their chart cost.
On an arithmetic irreducible input of relative defect at most one,
the same bound holds for its optima.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Set Coordinates AffineLine Factors
noncomputable section

variable {I : Type} [Finite I] {S D : ModelObj} {hS : S.M.StableOverAlgebraics}
    {f : I → S.X → Space twice} {W : WeightedVariation S.M 1}

theorem Presentation.optimalHeightBound_of_defect_le_one (P : Presentation W (values f))
    (h : ArithmeticParameters hS f) {g : S.X → D.X} (hg : S.M.RegularInCharts D.M g)
    (hi : Function.Injective (fun x => (g x,values f x))) {Y : Subvariety S.X}
    (hY : Chow.DefinedOverAlgebraics S.M.chow (Y : Set S.X))
    (hd : sdim (whole D.X) + W.V.data.a Y ≤ sdim Y + 1) : W.V.OptimalHeightBound (Y : Set S.X) := by
  obtain ⟨N,hN⟩ := P.full_pattern_height h hg hi
  apply W.V.optimalHeightBound_of_proper hS Y.isClosed
  refine ⟨N,fun Z hZ T hT hlt => hN hZ.1.2 ?_⟩
  have he := hZ.2 Y ⟨Subset.rfl,hY⟩ (hlt.trans_le hT.1)
  change W.V.data.a Z - sdim Z < W.V.data.a Y - sdim Y at he
  omega

variable (D B : ModelObj) (hD : D.M.StableOverAlgebraics) {hB : B.M.StableOverAlgebraics}
    {a : I → B.X → Space twice} (k : ℕ)

omit [Finite I] in
theorem ArithmeticParameters.power (h : ArithmeticParameters hB a) :
    ArithmeticParameters (D.power_stable B hD hB k) (externalMap D B a k) := by
  refine ⟨external_regular D B k h.regular,fun i σ x => ?_⟩
  change values a (D.slot B k i.1 ((D.power_stable B hD hB k).act σ x)) i.2 =
    σ (values a (D.slot B k i.1 x) i.2)
  rw [D.slot_act B hD hB,h.equivariant]

theorem arithmetic_axis : ArithmeticParameters stable_line axis :=
  ⟨fun _ => line.M.regular_id,fun i σ x => congrFun (values_axis_act σ x) i⟩

open PeriodSquare in
theorem arithmetic_axes : ArithmeticParameters stable_plane axes :=
  ⟨regular_axes,fun i σ x => by rw [values_axes]; exact congrFun (coords_act σ x) i⟩

include hD

theorem standard_power_special_height :
    ∃ N : ℕ, ∀ Y ∈ (D.joint line standard k).V.data.special,
      (D.joint line standard k).V.intrinsicHeight Y ≤ (2+(D.power line k).M.chartCost Y)^N :=
  (presentation_standard.power D line k).special_height (arithmetic_axis.power D line hD k)
    (D.param_regular line k) (external_injective D line k (f:=axis) (fun _ _ he => coord_injective (congrFun he 0)))
    (external_dim D line k (by rw [Nat.card_fin]; exact sdim_whole twice))

open PeriodSquare in
theorem square_power_special_height :
    ∃ N : ℕ, ∀ Y ∈ (D.joint plane weightedPair k).V.data.special,
      (D.joint plane weightedPair k).V.intrinsicHeight Y ≤ (2+(D.power plane k).M.chartCost Y)^N :=
  ((show Presentation weightedPair (values axes) from values_axes.symm ▸ presentation_square).power D plane k).special_height
    (arithmetic_axes.power D plane hD k) (D.param_regular plane k) (external_injective D plane k injective_axes)
    (external_dim D plane k (by rw [Nat.card_fin]; exact dim_plane))

theorem standard_power_height_defect_le_one {Y : Subvariety (D.power line k).X}
    (hY : Chow.DefinedOverAlgebraics (D.power line k).M.chow (Y : Set (D.power line k).X))
    (hd : sdim (whole D.X) + (D.joint line standard k).V.data.a Y ≤ sdim Y + 1) :
    (D.joint line standard k).V.OptimalHeightBound (Y : Set (D.power line k).X) :=
  (presentation_standard.power D line k).optimalHeightBound_of_defect_le_one (arithmetic_axis.power D line hD k)
    (D.param_regular line k) (external_injective D line k (f:=axis) (fun _ _ he => coord_injective (congrFun he 0))) hY hd

end
end ZilberPink.Legendre.IsogenyHeight
