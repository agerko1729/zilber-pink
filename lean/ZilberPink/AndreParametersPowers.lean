import ZilberPink.AndreParametersDense
import ZilberPink.AndreParametersOptima
import ZilberPink.EllipticFactorLine

/-!
# André–Oort for curves in finite powers of the Legendre line
-/

namespace ZilberPink.Legendre.Factors

open Set Coordinates AffineLine
noncomputable section

variable {I : Type} [Finite I] {S D : ModelObj} {f : I → S.X → Space twice}
    {g : S.X → D.X} {W : WeightedVariation S.M 1} (P : Parameters W (values f))
    (hg : S.M.RegularInCharts D.M g) (hf : ∀ i, S.M.RegularInCharts line.M (f i))
    (hi : Function.Injective (fun x => (g x,values f x)))
    (hd : sdim (whole S.X) = sdim (whole D.X) + Nat.card I)
include P hg hf hi hd

theorem Parameters.dense_CM_iff_special (hD : sdim (whole D.X) = 0)
    {Y : Subvariety S.X} (hy : sdim Y ≤ 1 ∨ W.V.data.a Y ≤ 2) :
    closure {x ∈ (Y : Set S.X) | ∀ i, values f x i ∈ exceptional} = (Y : Set S.X) ↔
      Y ∈ W.V.data.special := by
  letI := S.M.t1
  refine ⟨fun hh => (P.special_iff_dimension hg hf hi hd Y).mpr ?_,P.dense_CM_of_special hg hf hi hd⟩
  have hs := P.dimension_le hg hf hi Y
  have hn : 0 ≤ sdim Y := Int.natCast_nonneg _
  let A := {x ∈ (Y : Set S.X) | ∀ i, values f x i ∈ exceptional}
  change closure A = (Y : Set S.X) at hh
  by_cases hA : A.Finite
  · rw [hA.isClosed.closure_eq] at hh
    obtain ⟨x,hx,he⟩ := (W.V.domain_isGreatest Y).1
    have hh' : x ∈ A := hh.symm ▸ hx
    have ha := (P.point_zero_iff x).mpr hh'.2
    omega
  have hp : 0 < sdim Y := by
    obtain ⟨x,hx⟩ := Y.isIrreducible.1
    have hl : point x ≤ Y := singleton_subset_iff.mpr hx
    have he : point x ≠ Y := by
      intro he
      have ht : (Y : Set S.X).Finite := he ▸ finite_singleton x
      exact hA (ht.subset (fun _ h => h.1))
    have ht := sdim_strictMono S.smooth.1 (lt_of_le_of_ne hl he)
    rwa [S.point_dim] at ht
  by_contra he
  exact hA (P.finite_cm_on_curve hf (by omega) (by omega))

omit P hg hf hi hd

private theorem regular_axis' (i : Fin 1) : line.M.RegularInCharts line.M (axis i) := line.M.regular_id

private theorem injective_axis' : Function.Injective (values axis) :=
  fun _ _ h => coord_injective (congrFun h 0)

private theorem dim_axis' : sdim (whole line.X) = Nat.card (Fin 1) := by
  rw [Nat.card_fin]
  exact sdim_whole twice

variable (D : ModelObj) (k : ℕ) (Y : Subvariety (D.power line k).X)

private theorem cm_eq :
    {x ∈ (Y : Set _) | ∀ i, values (externalMap D line axis k) x i ∈ exceptional} =
      {x ∈ (Y : Set _) | ∀ i, coord (D.slot line k i x) ∈ exceptional} := by
  ext x
  exact and_congr_right fun _ => ⟨fun h i => h (i,0),fun h i => h i.1⟩

theorem standard_power_dense_CM (hs : Y ∈ (D.joint line standard k).V.data.special) :
    closure {x ∈ (Y : Set _) | ∀ i, coord (D.slot line k i x) ∈ exceptional} = (Y : Set _) := by
  rw [← cm_eq D k Y]
  exact (standardParameters.power D line k).dense_CM_of_special (D.param_regular line k)
    (external_regular D line k regular_axis') (external_injective D line k injective_axis')
    (external_dim D line k dim_axis') hs

/-- For ordinary powers, the converse holds on curves of arbitrary generic rank
and for inputs of generic orbit dimension at most two. -/
theorem standard_power_dense_CM_iff (hD : sdim (whole D.X) = 0)
    (h : sdim Y ≤ 1 ∨ (D.joint line standard k).V.data.a Y ≤ 2) :
    closure {x ∈ (Y : Set _) | ∀ i, coord (D.slot line k i x) ∈ exceptional} = (Y : Set _) ↔
      Y ∈ (D.joint line standard k).V.data.special := by
  rw [← cm_eq D k Y]
  exact (standardParameters.power D line k).dense_CM_iff_special (D.param_regular line k)
    (external_regular D line k regular_axis') (external_injective D line k injective_axis')
    (external_dim D line k dim_axis') hD h

theorem standard_power_finite_optima (ha : (D.joint line standard k).V.data.a Y ≤ 2) :
    (optima (D.joint line standard k).V.data.e (inside (Y : Set (D.power line k).X))).Finite :=
  (standardParameters.power D line k).finite_optima_of_domain_le_two (external_regular D line k regular_axis') ha

end
end ZilberPink.Legendre.Factors
