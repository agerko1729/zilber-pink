import ZilberPink.BKUCrossArithmetic
import ZilberPink.BKUCrossGrowth
import ZilberPink.BKUCrossLine

/-!
# Descent with retained coordinate images

For regular maps to punctured lines the arithmetic
envelope can increase the joint orbit dimension only if it
also enlarges an individual projected image. No finiteness
of the strict pair correspondences is required.
-/

namespace ZilberPink.Coordinates

open Set AffineLine WeightedVariation
noncomputable section

theorem Variation.dual_defined {P Q : Finset ℂ} {r s : ℕ} (V : Variation (model P) r)
    (W : Variation (model Q) s) (hw : W.weight = V.weight)
    (hs : ((model P).segre (model Q)).StableOverAlgebraics)
    {Y : Subvariety ((model P).Product (model Q))}
    (h₁ : ((model P).regular_fst (model Q)).imageClosure Y = whole (Space P))
    (h₂ : ((model P).regular_snd (model Q)).imageClosure Y = whole (Space Q))
    (hr : (V.productSum W hw).data.a Y < (V.productSum W hw).data.a (whole _)) :
    Chow.DefinedOverAlgebraics ((model P).segre (model Q)).chow (Y : Set _) := by
  have hl := ((model P).regular_fst (model Q)).sdim_imageClosure_le Y
  rw [h₁, sdim_whole] at hl
  apply V.product_divisor_defined (A := LineProduct.base P) (B := LineProduct.base Q) W hw hs h₁ h₂ hr
  change sdim (whole ((model P).Product (model Q))) ≤ sdim Y + 1
  rw [← (model P).productVariety_whole (model Q), (model P).sdim_productVariety, sdim_whole, sdim_whole]
  omega

namespace LineProduct

variable {B : ModelObj} {w : ℤ} {Z Y : Subvariety B.X} (hb : B.M.StableOverAlgebraics)
    (L : List (Axis B w))

include hb in
theorem domain_envelope_of_retained (hr : Retains L Z (hb.envelope Z)) :
    (sum (systems L)).V.data.a (hb.envelope Z) = (sum (systems L)).V.data.a Z := by
  apply WeightedVariation.domain_envelope_of_images (systems L) hb
  intro U hU
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hU
  exact ⟨base a.P, a.system, a.f, a.regular, rfl, hr a ha⟩

include hb in
theorem maxima_defined (ha : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X))
    (hz : Z ∈ maxima L Y) : Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) := by
  apply WeightedVariation.defined_of_images (systems L) hb ha (.refl _) hz.1 hz.2.2
  intro U hU
  obtain ⟨a, hh, rfl⟩ := List.mem_map.mp hU
  exact ⟨base a.P, a.system, a.f, a.regular, rfl, hz.2.1 a hh⟩

include hb in
theorem optimum_defined (ha : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X))
    (hz : Z ∈ optima (sum (systems L)).V.data.e (inside (Y : Set B.X))) (hr : Retains L Z Y) :
    Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) :=
  maxima_defined hb L ha ⟨hz.1, hr, CodimensionTest.orbit_growth_source (A := B) hz Subset.rfl⟩

end LineProduct
end
end ZilberPink.Coordinates
