import ZilberPink.EmbeddedRationalTest

/-!
# Recovering optima on a rational principal open from an embedded system
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open AffinePrincipal AffinePrincipal.Markers

theorem EmbeddedRationalTest.onCut (h : EmbeddedRationalTest) {d : ℕ} (q : RationalPolynomial d)
    (hq : q ≠ 0) {r : ℕ} (V : Variation (base _ (rationalMap_ne hq)).M r) :
    (optima V.data.e (inside univ)).Finite := by
  let p := rationalMap d q
  have hp : p ≠ 0 := rationalMap_ne hq
  let W := V.weightOneRealization
  let z : (base p hp).X := Classical.choice inferInstance
  obtain ⟨_,F,he⟩ := exists_identity_factor p hp W z
  have hb := h.apply (rationalCut_ne q hq) (map_cut q) (enlarged p hp W) z F he
  have hw : W ∈ family p hp W := List.mem_cons_self
  rw [← V.weightOneRealization_defect]
  refine hb.subset (optima_subset_of_increments _ _ _ fun X _ Y _ hxy => ?_)
  let U := (enlarged p hp W).V
  have hk : U.data.a X - W.V.data.a X ≤ U.data.a Y - W.V.data.a Y :=
    (WeightedVariation.quotient_of_mem hw).increment (base p hp).smooth hxy.le
  change (W.V.data.a Y - sdim Y) - (W.V.data.a X - sdim X) ≤
    (U.data.a Y - sdim Y) - (U.data.a X - sdim X)
  omega
end
end ZilberPink.Coordinates
