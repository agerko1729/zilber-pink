import ZilberPink.BBTSquareReciprocal
import ZilberPink.BBTSquareShiftTest
import ZilberPink.BBTSquareFactor
import ZilberPink.BBTSquareRings

/-!
# Two dominant algebraic period models at the ordered product level
-/

namespace ZilberPink.Legendre

open Coordinates Set Function AffineLine
open ModularSquare (Target into)
noncomputable section

namespace Reciprocal

theorem regular_jPlane : (model poles).RegularInCharts Target (into ∘ ModularSquare.values left right) :=
  ModularSquare.regular_values regular_first (regular_first.comp regular_forward)

def planeFactor (z : Line) : system.AlgebraicPeriodFactor (smooth poles) (product_monodromy z) Target :=
  ModularSquare.factor left right (smooth poles) (ranks z).2.2 z regular_jPlane

theorem reducedImage_eq (z : Line) : ((planeFactor z).reducedImage : Set _) = into '' hyperbola :=
  ModularSquare.imageModel_eq left right (smooth poles) (ranks z).2.2 z regular_jPlane j_range closed_hyperbola

theorem surjective_factor (z : Line) : Surjective (planeFactor z).restrictToImage.f :=
  ModularSquare.dominant_surjective left right (smooth poles) (ranks z).2.2 z regular_jPlane j_range closed_hyperbola

theorem ring_regular (z : Line) {t} (ht : t ∈ ((planeFactor z).reducedImage : Set _))
    {j} (hj : Target.rep t j ≠ 0) : IsRegularLocalRing (Target.localRing (planeFactor z).reducedImage ht hj) := by
  obtain ⟨x,hx⟩ := surjective_factor z ⟨t,ht⟩
  have he : (planeFactor z).f x = t := congrArg Subtype.val hx
  by_contra hn
  have h := ((planeFactor z).not_regular_at_iff he ht hj).mp hn
  rw [product_singular_empty] at h
  exact h

theorem factor_atypical_eq_pair (z : Line) : (planeFactor z).imageAtypical = {point plus,point minus} :=
  ((planeFactor z).imageAtypical_eq (product_level z).domain).trans (product_atypical_eq_pair z)

end Reciprocal

namespace ShiftPlane

theorem regular_jPlane : (model triple).RegularInCharts Target (into ∘ values) := by
  let f := ModularSquare.translated (F := triple) 0 (by simp [triple]) (by simp [triple])
  let g := ModularSquare.translated (F := triple) 1 (by simp [triple]) (by norm_num [triple])
  have h₀ : (model triple).RegularInCharts (model twice) f := ModularSquare.regular_translated _ _ _
  have h₁ : (model triple).RegularInCharts (model twice) g := ModularSquare.regular_translated _ _ _
  have he : (into ∘ values) = fun x => into ![jInvariant (coord (f x)),jInvariant (coord (g x))] := by
    funext x
    change into (values x) = _
    apply congrArg into
    rfl
  rw [he]
  exact ModularSquare.regular_values h₀ h₁

def planeFactor (z : Space triple) : pair.AlgebraicPeriodFactor (smooth triple) (product_monodromy z) Target :=
  ModularSquare.factor first second (smooth triple) (pair_ranks z).2.2 z regular_jPlane

theorem reducedImage_eq (z : Space triple) : ((planeFactor z).reducedImage : Set _) = into '' quartic :=
  ModularSquare.imageModel_eq first second (smooth triple) (pair_ranks z).2.2 z regular_jPlane j_range closed_quartic

theorem surjective_factor (z : Space triple) : Surjective (planeFactor z).restrictToImage.f :=
  ModularSquare.dominant_surjective first second (smooth triple) (pair_ranks z).2.2 z regular_jPlane j_range closed_quartic

theorem ring_not_regular_iff (z : Space triple) {t} (ht : t ∈ ((planeFactor z).reducedImage : Set _))
    {j} (hj : Target.rep t j ≠ 0) :
    ¬ IsRegularLocalRing (Target.localRing (planeFactor z).reducedImage ht hj) ↔
      ModularSquare.planeCoord (Target.point t) ∈ nodes := by
  obtain ⟨x,hx⟩ := surjective_factor z ⟨t,ht⟩
  have he : (planeFactor z).f x = t := congrArg Subtype.val hx
  have hv : ModularSquare.planeCoord (Target.point t) = values x := by
    rw [← he]
    exact ModularSquare.planeCoord.apply_symm_apply _
  exact ((planeFactor z).not_regular_at_iff he ht hj).trans ((product_singular_iff z x).trans (by rw [hv]))

theorem factor_atypical_iff (z : Space triple) (Y : Subvariety (Space triple)) :
    Y ∈ (planeFactor z).imageAtypical ↔
      ∃ x : Space triple, Y = point x ∧ values x ∈ nodes ∧ PeriodMatch (first.f x) (second.f x) := by
  rw [(planeFactor z).imageAtypical_eq (product_level z).domain,product_atypical_iff]

end ShiftPlane

end
end ZilberPink.Legendre
