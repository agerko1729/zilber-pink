import ZilberPink.CFComplexInputs

/-!
# A sufficient arithmetic realization

The two separate requirements are a geometric realization
and an arithmetic finiteness assertion about its external
powers. The record below contains only the former. It asks
for an actual Hodge quotient and records explicitly the
constant shift for fixed factors.
-/

namespace ZilberPink.Coordinates.Variation

open Set Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)

/-- Sufficient data for the embedding, projection and covering
steps. The variation on the ambient model has one pure weight.
Agreement up to a constant concerns orbit ranks on all loci. -/
structure PowerRealization where
  C : ModelObj
  K : Type
  [group : Group K]
  [finite : Finite K]
  [act : MulAction K C.X]
  [cont : ContinuousConstSMul K C.X]
  f : C.X → X
  regular : C.M.RegularInCharts M f
  closed : IsClosedMap f
  onto : Function.Surjective f
  orbits : ∀ x y, f x = f y → ∃ g : K, g • x = y
  B : ModelObj
  stable : B.M.StableOverAlgebraics
  i : C.X → B.X
  map : C.M.RegularInCharts B.M i
  embedding : IsEmbedding i
  locallyClosed : IsLocallyClosed (range i)
  w : ℤ
  W : WeightedVariation B.M w
  U : WeightedVariation C.M w
  quotient : (W.V.pullback map).LocalHodgeQuotient U.V
  c : ℤ
  shift : ∀ Z, (V.pullback regular).data.a Z = U.V.data.a Z + c

attribute [instance] PowerRealization.group PowerRealization.finite PowerRealization.act PowerRealization.cont

variable {V}

theorem PowerRealization.finite_of_ambient (R : V.PowerRealization) (hs : M.Smooth)
    (h : R.W.V.FiniteOptima) : V.FiniteOptima := by
  have he := h.embedding R.map R.embedding R.locallyClosed
  have hq := he.quotient R.C.smooth R.quotient
  exact FiniteOptima.of_cover hs R.regular R.closed R.onto R.orbits (hq.shift R.c R.shift)

theorem PowerRealization.finiteOptima (R : V.PowerRealization) (hs : M.Smooth)
    (h : R.B.ArithmeticPowerFinite R.W) : V.FiniteOptima :=
  R.finite_of_ambient hs (R.B.finiteOptima_of_arithmetic_powers R.W R.stable h)

end ZilberPink.Coordinates.Variation
