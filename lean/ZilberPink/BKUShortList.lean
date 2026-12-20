import ZilberPink.IrredFactorsComplex

/-!
# A repetition-free moving list of length at most a third of the Lie dimension
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace IrreducibleFactors

open WeightedVariation
variable {B : ModelObj} {z : B.X}
local notation "W" => WeightedVariation B.M 0

theorem factor_length (L : List W) (h : ∀ T ∈ L, Factor (B:=B) z T) :
    3 * L.length ≤ (sum L).r := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons T L ih =>
    have ht := (h T (by simp)).ranks
    have hk := ih (fun U hu => h U (List.mem_cons_of_mem _ hu))
    change 3 * (L.length+1) ≤ T.r + (sum L).r
    omega

theorem decompose_nodup (U : W) (hf : U.V.FullMonodromyLie B.smooth z)
    (hr : U.V.monodromyDimension z = U.r) (hp : 0 < U.r) :
    ∃ K : List W, K.Nodup ∧ 3 * K.length ≤ U.r ∧ (∀ T ∈ K, Factor (B:=B) z T) ∧
      (sum K).V.data.a = U.V.data.a := by
  classical
  obtain ⟨L,hL,he,hv⟩ := decompose (B:=B) U hf hr hp
  let K := L.toFinset.toList
  have hk (T : W) : T ∈ K ↔ T ∈ L := by simp [K]
  have hn : K.length ≤ L.length := by
    rw [show K.length = L.toFinset.card by simp [K]]
    exact Multiset.toFinset_card_le _
  have hj := factor_length (B:=B) L hL
  refine ⟨K,L.toFinset.nodup_toList,by omega,fun _ h => hL _ ((hk _).mp h),?_⟩
  have hu : (sum L).V.LocalHodgeRepresentation (sum K).V :=
    representation_sum _ fun T h => (quotient_of_mem ((hk T).mp h)).representation
  have hw : (sum K).V.LocalHodgeRepresentation (sum L).V :=
    representation_sum _ fun T h => (quotient_of_mem ((hk T).mpr h)).representation
  funext Y
  exact (le_antisymm (hu.orbit_le Y) (hw.orbit_le Y)).trans (hv.orbit Y).symm

end IrreducibleFactors

end
end ZilberPink.Coordinates
