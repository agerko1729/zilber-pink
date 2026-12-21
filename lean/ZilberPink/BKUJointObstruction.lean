import ZilberPink.BKUJointResidual

/-!
# Criteria for exclusion from the residual point estimate
-/

namespace ZilberPink.Coordinates.JointCentralizer

open Function Set Filter
open scoped Topology
noncomputable section

open WeightedVariation PairProjector PairLoss Classical
variable {B : ModelObj} {w : ℤ} (hb : B.M.StableOverAlgebraics)
    (L : List (WeightedVariation B.M w)) (hp : ∀ U ∈ L, 0 < U.V.data.p (whole B.X))
    {Y Z : Subvariety B.X} {x : B.X}

include hp in
theorem residual_remaining_pair (hx : x ∈ (sum L).V.residualDrops hb Y)
    (hz : x ∈ (Z : Set B.X)) (hle : Z ≤ Y) (hd : (sum L).V.data.e Z ≤ (sum L).V.pointOrbitRank x) :
    ∃ U ∈ remaining hb Z L, 1 < U.V.data.a (whole B.X) ∧
      ∃ T ∈ remaining hb Z L, 0 < directed U T Z Y := by
  obtain ⟨hl,hr⟩ := residual_remaining_loss hb L hp hx hz hle hd
  let K := remaining hb Z L
  have ht : loss (sum (smallFactors (B:=B) K)) Z Y < loss (sum K) Z Y :=
    sub_pos.mp (lt_of_lt_of_le (by norm_num : (0 : ℤ) < 2) (hl.trans hr))
  obtain ⟨U,hu,hn,T,ht',hg⟩ := exists_pair_of_relative_loss K _ (smallFactors_subset (B:=B) K) hle ht
  exact ⟨U,hu,lt_of_not_ge (fun h => hn ((mem_smallFactors K U).mpr ⟨hu,h⟩)),T,ht',hg⟩

/-- Allow a different arithmetic subsystem for each optimum. -/
theorem residual_empty_of_remainders
    (h : ∀ Z ∈ optima (sum L).V.data.e (inside (Y : Set B.X)), Z < Y →
      ∃ K : List (WeightedVariation B.M w), (sum K).V.ArithmeticSpecials (B:=B) ∧
        (L.map fun U => if U ∈ K then 0 else remainder hb Z U).sum ≤
          gain hb Y L + max 1 (sdim (hb.envelope Z) - sdim Z)) :
    (sum L).V.residualDrops hb Y = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hm := sdim_strictMono B.smooth.1
  obtain ⟨Z,hZ,hxZ,hd⟩ := exists_optimal_above sdim (sum L).V.data.e (inside (Y : Set B.X)) (sdim Y)
    (fun _ hu => hm.monotone hu) (fun _ _ _ _ hv => hm hv)
    (x:=point x) (singleton_subset_iff.mpr hx.1)
  rw [Variation.source_defect_point] at hd
  obtain ⟨hu,hv⟩ := residual_gain hb L hx (show x ∈ (Z : Set B.X) from hxZ rfl) hZ.1 hd
  have hs := hx.2.1
  have ht : Z < Y := lt_of_le_of_ne hZ.1 fun he => by
    subst Z
    omega
  obtain ⟨K,hk,hl⟩ := h Z hZ ht
  have hh := gain_bound_arithmetic hb Z L K hk
  omega

end
end ZilberPink.Coordinates.JointCentralizer
