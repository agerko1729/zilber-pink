import ZilberPink.CFRealization
import ZilberPink.FFShift
import ZilberPink.FFKernelDimension

/-!
# Power realizations with a locally fixed Lie kernel

The ambient variation and the retained variation have the
same weight. Their weight can differ from that of the
original variation. The cover, embedding and local
projections are inputs. The orbit shift is derived.
-/

namespace ZilberPink.Coordinates.Variation

open Set Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)

/-- Build a power realization from a projection of the pulled-back
Lie spaces with locally fixed kernel modulo the flag stabilizers. -/
noncomputable def PowerRealization.ofFixedProjection
    (C : ModelObj) (K : Type) [Group K] [Finite K] [MulAction K C.X] [ContinuousConstSMul K C.X]
    {f : C.X → X} (hf : C.M.RegularInCharts M f) (hc : IsClosedMap f) (ho : Function.Surjective f)
    (hk : ∀ x y, f x = f y → ∃ g : K, g • x = y)
    (B : ModelObj) (hb : B.M.StableOverAlgebraics) {i : C.X → B.X} (hi : C.M.RegularInCharts B.M i)
    (he : IsEmbedding i) (hl : IsLocallyClosed (range i))
    {w : ℤ} (W : WeightedVariation B.M w) (U : WeightedVariation C.M w)
    (hq : (W.V.pullback hi).LocalHodgeQuotient U.V)
    (hp : (V.pullback hf).LocalFixedProjection U.V) : V.PowerRealization where
  C := C
  K := K
  f := f
  regular := hf
  closed := hc
  onto := ho
  orbits := hk
  B := B
  stable := hb
  i := i
  map := hi
  embedding := he
  locallyClosed := hl
  w := w
  W := W
  U := U
  quotient := hq
  c := (V.pullback hf).data.a (whole C.X) - U.V.data.a (whole C.X)
  shift := hp.shift C.smooth

end ZilberPink.Coordinates.Variation
