import ZilberPink.MRConclusion
import ZilberPink.MRTrace

/-!
# A sufficient Betti inclusion for finiteness

Compare Proposition 7.1 of the manuscript. This transfer
does not require the inclusion to respect the filtrations
or the map to the stable model to be a closed immersion.
Both variations must already exist.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth}
    (C : ModelObj) {f : C.X → X} (hf : C.M.RegularInCharts M f) (hc : IsCoveringMap hf.onPoints)
    (ho : Function.Surjective f) (hh : ∀ x, (f ⁻¹' {x}).Finite) (z : C.X) (D : V.MonodromySplit hs (f z))
    (B : ModelObj) (hb : B.M.StableOverAlgebraics) (W : WeightedVariation B.M 0)
    {j : C.X → B.X} (hj : C.M.RegularInCharts B.M j)

include hc ho hh hb

theorem finiteOptima_of_moving_inclusion (A : Matrix (Fin W.r) (Fin D.s) ℂ) (hA : Function.Injective A.mulVec)
    (h : ∀ γ : Path (C.M.point z) (C.M.point z), ((W.V.pullback hj).transportChange γ).l * A =
      A * ((D.moving.variation.pullback hf).transportChange γ).l)
    (ha : B.ArithmeticJointFinite W) : V.FiniteOptima := by
  obtain ⟨F, hF⟩ := (W.V.pullback hj).exists_loopMap_of_injective (D.moving.variation.pullback hf) z A hA h
  let R : V.MovingLoopRealization hs := ⟨C, f, hf, hc, ho, hh, z, D, B, hb, W, j, hj, F, hF⟩
  exact R.finiteOptima ha

theorem finiteOptima_of_moving_trace
    (h : ∀ γ : Path (C.M.point z) (C.M.point z), ((W.V.pullback hj).transportChange γ).l.trace =
      ((D.moving.variation.pullback hf).transportChange γ).l.trace)
    (ha : B.ArithmeticJointFinite W) : V.FiniteOptima := by
  obtain ⟨F, hF⟩ := (W.V.pullback hj).exists_loopMap_of_trace (D.moving.variation.pullback hf) z C.smooth h
  let R : V.MovingLoopRealization hs := ⟨C, f, hf, hc, ho, hh, z, D, B, hb, W, j, hj, F, hF⟩
  exact R.finiteOptima ha

end ZilberPink.Coordinates.Variation
