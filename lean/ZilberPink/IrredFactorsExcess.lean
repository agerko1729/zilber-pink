import ZilberPink.IrredFactorsComplex

/-!
# Selecting a short list while retaining a prescribed lower bound on excess
-/

namespace ZilberPink.Coordinates.IrreducibleFactors

open Function Set Filter
open scoped Topology
noncomputable section

open WeightedVariation SpinSweep
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}

open PointExcess Classical
variable {arith : Prop} {Y : Subvariety B.X} {k : ℤ} {w : ℤ}
local notation "W" => WeightedVariation B.M w

theorem dense_cost (L : List W) (hk : 0 ≤ k) (h : PointExcess.Dense arith (sum L).V Y k) :
    ∃ K : List W, K.Nodup ∧ K ⊆ L ∧ K.length ≤ 2 * (sdim Y + k).toNat ∧ PointExcess.Dense arith (sum K).V Y k := by
  letI := B.M.t1
  refine select_dense (B:=B) L (fun K => PointExcess.drops arith (sum K).V Y k) h ?_
  rintro x ⟨hx,ha,ht⟩
  have h₀ : 0 ≤ sdim Y := Int.natCast_nonneg _
  rw [Variation.source_defect_sdim,←Variation.domain_point] at ht
  obtain ⟨S,hs,hn,hd⟩ := PairLoss.select_loss (B:=B) L (Z:=point x) (Y:=Y) (singleton_subset_iff.mpr hx)
    (sdim Y+k).toNat (by unfold PairLoss.loss;omega)
  unfold PairLoss.loss at hd
  refine ⟨S,hs,hn,hx,ha,?_⟩
  rw [Variation.source_defect_sdim,←Variation.domain_point]
  omega

theorem dense_factors {U : WeightedVariation B.M 0} (hf : U.V.FullMonodromyLie B.smooth z)
    (hr : U.V.monodromyDimension z = U.r) (hp : 0 < U.r) (hk : 0 ≤ k) (h : PointExcess.Dense arith U.V Y k) :
    ∃ K : List (WeightedVariation B.M 0), K.Nodup ∧ K.length ≤ 2 * (sdim Y + k).toNat ∧
      (∀ T ∈ K, Factor (B:=B) z T) ∧ PointExcess.Dense arith (sum K).V Y k := by
  obtain ⟨L,hL,_,he⟩ := decompose (B:=B) U hf hr hp
  obtain ⟨K,hk',hl,hn,hK⟩ := dense_cost L hk (h.orbit (fun Z => (he.orbit Z).symm))
  exact ⟨K,hk',hn,fun _ h' => hL _ (hl h'),hK⟩

end
end ZilberPink.Coordinates.IrreducibleFactors
