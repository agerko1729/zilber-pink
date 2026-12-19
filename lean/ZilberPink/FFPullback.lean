import ZilberPink.FFPeriodZero

/-!
# Frozen slots of a geometric quotient

The moving system need only be a local Hodge quotient of
a pulled-back system. The extra maps are constant maps to
the images of the selected source points.
-/

namespace ZilberPink.Coordinates.WeightedVariation

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel Y m} {w : ℤ} {g : X → Y}
    (hg : M.RegularInCharts N g) (W : WeightedVariation N w)

def frozenMaps (g : X → Y) (L : List X) : Fin (L.length + 1) → X → Y :=
  Fin.cases g fun j _ => g (L.get j)

include hg in
theorem frozenMaps_regular (L : List X) (k : Fin (L.length + 1)) :
    M.RegularInCharts N (frozenMaps g L k) :=
  Fin.cases hg (fun j => M.regular_const N (g (L.get j))) k

theorem sum_pullback_frozenMaps (L : List X) :
    sum (List.ofFn (fun k => pullback (frozenMaps_regular hg L k) W)) = (pullback hg W).withFrozen L := by
  let U := pullback hg W
  rw [List.ofFn_succ]
  change U.plus (sum (List.ofFn (U.freeze ∘ L.get))) = U.plus (sum (L.map U.freeze))
  rw [← List.map_ofFn, List.ofFn_get]

variable [IrreducibleSpace X] (V C : WeightedVariation M w)

/-- One power order suffices. Its slot number exceeds the
dimension of the constant point Lie algebra by at least one. -/
theorem finiteOptima_plus_of_maps (hs : M.Smooth) (hq : (W.V.pullback hg).LocalHodgeQuotient V.V)
    (hp : C.V.data.p (whole X) = 0) (z : X) {k : ℕ} (hk : C.V.dimPointLie z ≤ k)
    (hf : ∀ (f : Fin (k + 1) → X → Y) (h : ∀ i, M.RegularInCharts N (f i)),
      (sum (List.ofFn fun i => pullback (h i) W)).V.FiniteOptima) : (V.plus C).V.FiniteOptima := by
  apply V.finiteOptima_plus_of_period_zero C hs hp z hk
  intro L hL
  subst k
  have he := hf _ (frozenMaps_regular hg L)
  rw [sum_pullback_frozenMaps hg W L] at he
  exact he.quotient hs (quotient_withFrozen (V := pullback hg W) hq L)

end ZilberPink.Coordinates.WeightedVariation
