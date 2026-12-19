import ZilberPink.LegendreAutComparison
import ZilberPink.LegendreAutLinear
import ZilberPink.UpperChartsFuchsian

/-!
# Rational Hodge maps in arbitrary elliptic markings
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

namespace Parameter

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel Y m}
    {A : Parameter M} {B : Parameter N} {i x : X} {j y : Y} {T : Mat 2}

theorem matches_of_filtered (h : MapsTo T.mulVec (step label (A.variation.H i x) 1)
    (step label (B.variation.H j y) 1)) : Matches T (A.charts.value i x) (B.charts.value j y) := by
  let v := ![A.charts.value i x,1]
  have he := (B.charts.step_variation j y _).mp (h ((A.charts.step_variation i x v).mpr (by simp [v])))
  simpa [Matches,v,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using he

theorem algebraic_hodgeMap (hi : x ∈ A.charts.patch i) (hj : y ∈ B.charts.patch j)
    (ha : IsAlgebraic ℚ (A.f x)) (ht : ∀ k l, ∃ q : ℚ, (q:ℂ) = T k l)
    (h : MapsTo T.mulVec (step label (A.variation.H i x) 1) (step label (B.variation.H j y) 1)) :
    ∀ k l, IsAlgebraic ℚ ((B.comparison j y * T * A.frame i x) k l) := by
  have he := matches_of_filtered h
  obtain h₀ | ⟨e,rfl⟩ := he.zero_or_iso (A.charts.pos _ _ hi).ne' (B.charts.pos _ _ hj).ne' ht
  · intro k l
    rw [h₀,mul_zero,zero_mul]
    exact isAlgebraic_zero
  let u := A.variation.transition hi (A.charts.covers x)
  let v := B.variation.transition (B.charts.covers y) hj
  have h₁ : Matches u.l (A.charts.value x x) (A.charts.value i x) := A.charts.mobius i x x hi (A.charts.covers x)
  have h₂ : Matches v.l (B.charts.value j y) (B.charts.value y y) := B.charts.mobius y j y (B.charts.covers y) hj
  let F := (v.comp e).comp u
  have hf : Matches F.l ((Patch.pick (A.f x)).value (A.f x)) ((Patch.pick (B.f y)).value (B.f y)) :=
    (h₂.compose he).compose h₁
  have hh := algebraic_deRhamMap (by simp [twice,A.nonzero x,A.ne_one x])
    (by simp [twice,B.nonzero y,B.ne_one y]) ha F hf
  have hg : deRhamMap (A.f x) (B.f y) F.l = B.comparison j y * e.l * A.frame i x := by
    change B.comparison y y * (B.charts.transport y j y * e.l * A.charts.transport i x x) * A.frame x x = _
    rw [← mul_assoc,← mul_assoc,B.comparison_transition (B.charts.covers y) hj,
      mul_assoc,← A.frame_transition hi (A.charts.covers x)]
  rwa [hg] at hh

private theorem algebraic_product {U V : Mat 2}
    (hu : ∀ k l, IsAlgebraic ℚ (U k l)) (hv : ∀ k l, IsAlgebraic ℚ (V k l)) :
    ∀ k l, IsAlgebraic ℚ ((U * V) k l) := by
  intro k l
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  exact ((hu k 0).mul (hv 0 l)).add ((hu k 1).mul (hv 1 l))

private theorem algebraic_scale {x : ℂ} (ha : IsAlgebraic ℚ x) :
    ∀ k l, IsAlgebraic ℚ (eulerScale x k l) := by
  intro k l
  fin_cases k <;> fin_cases l
  · exact isAlgebraic_one
  · exact isAlgebraic_zero
  · exact isAlgebraic_zero
  · exact ha

theorem algebraic_eulerMap (hi : x ∈ A.charts.patch i) (hj : y ∈ B.charts.patch j)
    (ha : IsAlgebraic ℚ (A.f x)) (hb : IsAlgebraic ℚ (B.f y)) (ht : ∀ k l, ∃ q : ℚ, (q:ℂ) = T k l)
    (h : MapsTo T.mulVec (step label (A.variation.H i x) 1) (step label (B.variation.H j y) 1)) :
    ∀ k l, IsAlgebraic ℚ (((eulerFrame (B.sheet j).sol (B.f y))⁻¹ * T * eulerFrame (A.sheet i).sol (A.f x)) k l) := by
  have he : (eulerScale (B.f y))⁻¹ = eulerScale (B.f y)⁻¹ := Matrix.inv_eq_right_inv (by
    ext k l
    fin_cases k <;> fin_cases l <;> simp [eulerScale,Matrix.mul_apply,Fin.sum_univ_two,B.nonzero y])
  have hh := algebraic_product (algebraic_product (algebraic_scale hb.inv) (algebraic_hodgeMap hi hj ha ht h))
    (algebraic_scale ha)
  simpa only [eulerFrame,Matrix.mul_inv_rev,he,comparison,frame,mul_assoc] using hh

end Parameter
end
end ZilberPink.Legendre
