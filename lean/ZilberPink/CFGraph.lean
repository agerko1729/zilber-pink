import ZilberPink.CFRealization
import ZilberPink.PGAmbientGraph

/-!
# Replacing a regular map by its graph

The model containing the graph is stable even when the
source and graph themselves do not descend. The remaining
arithmetic power hypothesis concerns the variation pulled
back by the second projection from this enlarged model.
-/

namespace ZilberPink.Coordinates

open Set

namespace ModelObj

variable (S B : ModelObj) {w : ℤ} (W : WeightedVariation B.M w)

noncomputable def onGraphAmbient : WeightedVariation (S.ambient.product B).M w :=
  WeightedVariation.pullback (S.ambient.M.regular_snd B.M) W

theorem finiteOptima_pullback {g : S.X → B.X} (hg : S.M.RegularInCharts B.M g)
    (hb : B.M.StableOverAlgebraics)
    (h : (S.ambient.product B).ArithmeticPowerFinite (S.onGraphAmbient B W)) :
    (W.V.pullback hg).FiniteOptima := by
  have hf := (S.ambient.product B).finiteOptima_of_arithmetic_powers _ (S.ambientGraph_stable B hb) h
  exact hf.embedding (S.regular_ambientGraph B hg) (S.isEmbedding_ambientGraph B hg)
    (S.isLocallyClosed_range_ambientGraph B hg)

end ModelObj

namespace Variation.PowerRealization

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (C B : ModelObj) {w : ℤ}
    (K : Type) [Group K] [Finite K] [MulAction K C.X] [ContinuousConstSMul K C.X]
    {f : C.X → X} (hf : C.M.RegularInCharts M f) (hc : IsClosedMap f) (ho : Function.Surjective f)
    (hk : ∀ x y, f x = f y → ∃ k : K, k • x = y) {g : C.X → B.X} (hg : C.M.RegularInCharts B.M g)
    (hb : B.M.StableOverAlgebraics) (W : WeightedVariation B.M w) (U : WeightedVariation C.M w)
    (hq : (W.V.pullback hg).LocalHodgeQuotient U.V)
    (c : ℤ) (he : ∀ Z, (V.pullback hf).data.a Z = U.V.data.a Z + c)

/-- Only the map from the cover to the stable slot model is
needed. It can have positive-dimensional fibers. -/
noncomputable def ofMap : V.PowerRealization where
  C := C
  K := K
  f := f
  regular := hf
  closed := hc
  onto := ho
  orbits := hk
  B := C.ambient.product B
  stable := C.ambientGraph_stable B hb
  i := C.ambientGraph B g
  map := C.regular_ambientGraph B hg
  embedding := C.isEmbedding_ambientGraph B hg
  locallyClosed := C.isLocallyClosed_range_ambientGraph B hg
  w := w
  W := C.onGraphAmbient B W
  U := U
  quotient := hq
  c := c
  shift := he

end Variation.PowerRealization
end ZilberPink.Coordinates
