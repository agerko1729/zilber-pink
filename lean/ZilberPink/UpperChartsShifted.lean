import ZilberPink.UpperChartsCertificate
import ZilberPink.UpperChartsBlock
import ZilberPink.LegendrePeriod

/-!
# Arithmetic de Rham presentations on punctured affine lines
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts
open AffineLine

variable {F : Finset ℂ} {c : ℂ} {x : Space F} {d : ℕ}

theorem shifted_regular (h₀ : c ∈ F) (h₁ : c + 1 ∈ F) (hc : IsAlgebraic ℚ c)
    (L : (model F).ImmersedPlot (whole (Space F)) x d) :
    RegularOverAlgebraics ((model F).chart L.j ∘ L.g) ((shifted F c h₀ h₁).f ∘ L.g) := by
  let b : algebraicClosure ℚ ℂ := ⟨c,mem_algebraicClosure_iff.mpr hc⟩
  refine ⟨MvPolynomial.X 1 - MvPolynomial.C b * MvPolynomial.X 0,MvPolynomial.X 0,?_⟩
  filter_upwards [L.chart] with t ht
  simp only [MvPolynomial.eval₂_X,MvPolynomial.eval₂_sub,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_C]
  let v := (model F).rep (L.g t) L.j
  change 1/v ≠ 0 ∧ coord (L.g t)-c = (coord (L.g t)/v-c*(1/v))/(1/v)
  change v ≠ 0 at ht
  refine ⟨div_ne_zero one_ne_zero ht,?_⟩
  field_simp

def shiftedPatch (h₀ : c ∈ F) (h₁ : c + 1 ∈ F) (hc : IsAlgebraic ℚ c)
    (L : (model F).ImmersedPlot (whole (Space F)) x d) :
    (shifted F c h₀ h₁).variation.ArithmeticPatch L :=
  (shifted F c h₀ h₁).arithmeticPatch L x ((shifted F c h₀ h₁).charts.covers x) (shifted_regular h₀ h₁ hc L)

def usualPatch {x : Space twice} (L : (model twice).ImmersedPlot (whole (Space twice)) x d) :
    usual.variation.ArithmeticPatch L :=
  shiftedPatch _ _ isAlgebraic_zero L

def firstPatch {x : Space triple} (L : (model triple).ImmersedPlot (whole (Space triple)) x d) :
    first.variation.ArithmeticPatch L :=
  shiftedPatch _ _ isAlgebraic_zero L

def secondPatch {x : Space triple} (L : (model triple).ImmersedPlot (whole (Space triple)) x d) :
    second.variation.ArithmeticPatch L :=
  shiftedPatch _ _ isAlgebraic_one L

def pairPatch {x : Space triple} (L : (model triple).ImmersedPlot (whole (Space triple)) x d) :
    (first.variation.directSum second.variation rfl).ArithmeticPatch L :=
  (firstPatch L).directSum (secondPatch L) rfl rfl

end
end ZilberPink.Legendre
