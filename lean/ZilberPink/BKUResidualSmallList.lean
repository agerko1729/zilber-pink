import ZilberPink.BKUResidualSmallLoss
import ZilberPink.BKUReturnSpecials

/-!
# Residual losses outside the factors of small orbit dimension

When the period of each retained summand fills its orbit of
dimension at most one, the retained sum has arithmetic special
subvarieties. Its joint loss can be subtracted even when some
of its summands have identical periods.
-/

namespace ZilberPink.Coordinates.PairProjector

open Set WeightedVariation PairLoss Classical
noncomputable section
variable {B : ModelObj} {w : ℤ}
local notation "W" => WeightedVariation B.M w

/-- Small refers to the generic orbit dimension, not to the
rank of the underlying lattice. -/
def smallFactors (L : List W) : List W :=
  L.filter fun U => decide (U.V.data.a (whole B.X) ≤ 1)

variable (hb : B.M.StableOverAlgebraics) (L : List (WeightedVariation B.M w))
    (hp : ∀ U ∈ L, 0 < U.V.data.p (whole B.X)) {Y : Subvariety B.X}

theorem mem_smallFactors (U : W) :
    U ∈ smallFactors (B:=B) L ↔ U ∈ L ∧ U.V.data.a (whole B.X) ≤ 1 := by
  simp [smallFactors]

theorem smallFactors_subset : smallFactors (B:=B) L ⊆ L :=
  fun _ h => ((mem_smallFactors L _).mp h).1

theorem small_representation : (sum L).V.LocalHodgeRepresentation (sum (smallFactors (B:=B) L)).V :=
  representation_sum _ fun _ h => (quotient_of_mem (smallFactors_subset L h)).representation

include hb hp in
theorem small_specials : (sum (smallFactors (B:=B) L)).V.ArithmeticSpecials (B:=B) := by
  apply RankOneProducts.filling_specials hb
  intro U hU
  obtain ⟨hu,ha⟩ := (mem_smallFactors L U).mp hU
  have h := hp U hu
  exact ⟨by omega,ha⟩

include hp in
theorem exceptional_empty_of_small (hs : ∀ U ∈ L, U.V.data.a (whole B.X) ≤ 1) (Y : Subvariety B.X) :
    IrreducibleFactors.exceptional hb Y (sum L).V = ∅ := by
  apply IrreducibleFactors.exceptional_empty
  apply RankOneProducts.filling_specials hb
  intro U hu
  have h := hp U hu
  have ha := hs U hu
  exact ⟨by omega,ha⟩

include hp in
theorem residual_empty_of_small_gap
    (hr : (sum L).V.data.a Y - (sum (smallFactors (B:=B) L)).V.data.a Y ≤
      max 1 (sdim (hb.envelope Y) - (sum (smallFactors (B:=B) L)).V.data.p (hb.envelope Y))) :
    (sum L).V.residualDrops hb Y = ∅ :=
  (small_representation L).residual_empty_of_period_gap hb (small_specials hb L hp) hr

include hp in
/-- The sum can count the same geometric constraint more than
once. It bounds the true remaining loss from above. -/
theorem residual_small_loss {x : B.X} (hx : x ∈ (sum L).V.residualDrops hb Y) :
    let K := smallFactors (B:=B) L
    let e := (sum L).V.data.a Y - (sum L).V.pointOrbitRank x - sdim (hb.envelope Y)
    let D := (sum K).V.orbitExtensionBound hb (point x) Y
    2 ≤ D + e ∧ D + e ≤ loss (sum L) (point x) Y - loss (sum K) (point x) Y ∧
      loss (sum L) (point x) Y - loss (sum K) (point x) Y ≤
        ∑ U ∈ L.toFinset \ K.toFinset, ∑ T ∈ L.toFinset, directed U T (point x) Y := by
  obtain ⟨he,hh,ht⟩ := residual_enlargement_pairs hb L _ (smallFactors_subset L) (small_specials hb L hp)
    hx (mem_singleton x) (show point x ≤ Y from singleton_subset_iff.mpr hx.1) ((sum L).V.source_defect_point x).le
  rw [B.point_dim,sub_zero] at he hh
  have hr := hx.2.1
  refine ⟨?_,hh,ht⟩
  unfold Variation.orbitExtensionBound
  omega

include hp in
theorem residual_large_pair {x : B.X} (hx : x ∈ (sum L).V.residualDrops hb Y) :
    ∃ U ∈ L, 1 < U.V.data.a (whole B.X) ∧ ∃ T ∈ L, 0 < directed U T (point x) Y := by
  obtain ⟨ht,hl,_⟩ := residual_small_loss hb L hp hx
  obtain ⟨U,hu,hn,T,ht,hp⟩ := exists_pair_of_relative_loss L _ (smallFactors_subset L)
    (show point x ≤ Y from singleton_subset_iff.mpr hx.1) (by omega)
  exact ⟨U,hu,lt_of_not_ge fun h => hn ((mem_smallFactors L U).mpr ⟨hu,h⟩),T,ht,hp⟩

end
end ZilberPink.Coordinates.PairProjector
