import ZilberPink.PairLossBound
import ZilberPink.PointExcessSets
import ZilberPink.PairGainDense

/-!
# A single short sublist witnesses a Zariski dense family of point drops
-/

namespace ZilberPink.Coordinates.IrreducibleFactors

open Function Set Filter
open scoped Topology
noncomputable section

open WeightedVariation
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}

open Classical
variable {w : ℤ} {Y : Subvariety B.X} {s : Set B.X} {n : ℕ} {arithmetic : Prop}
local notation "W" => WeightedVariation B.M w

theorem select_dense (L : List W) (P : List W → Set B.X) (h : (Y : Set B.X) ⊆ closure s)
    (hs : ∀ x ∈ s, ∃ S ⊆ L.toFinset, S.card ≤ n ∧ x ∈ P S.toList) :
    ∃ K : List W, K.Nodup ∧ K ⊆ L ∧ K.length ≤ n ∧ (Y : Set B.X) ⊆ closure (P K) := by
  let A := L.toFinset.powerset.filter (fun S => S.card ≤ n)
  have he : (Y : Set B.X) ⊆ ⋃ S : ↥A, closure (P S.val.toList) := by
    refine h.trans (closure_minimal ?_ (isClosed_iUnion_of_finite fun _ => isClosed_closure))
    intro x hx
    obtain ⟨S,hS,hk,ht⟩ := hs x hx
    have hm : S ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS,hk⟩
    exact mem_iUnion.mpr ⟨⟨S,hm⟩,subset_closure ht⟩
  obtain ⟨S,hS⟩ := Cover.one_member Y.isIrreducible _ (fun _ => isClosed_closure) (fun _ hx => mem_iUnion.mp (he hx))
  obtain ⟨hl,hk⟩ := Finset.mem_filter.mp S.property
  refine ⟨S.val.toList,S.val.nodup_toList,?_,by simpa using hk,hS⟩
  exact fun x hx => List.mem_toFinset.mp (Finset.mem_powerset.mp hl (Finset.mem_toList.mp hx))

theorem select_point (L : List W) {x : B.X} (hd : sdim Y ≤ n) (h : x ∈ PointExcess.drops arithmetic (sum L).V Y 1) :
    ∃ S ⊆ L.toFinset, S.card ≤ 2 * (n+1) ∧ x ∈ PointExcess.drops arithmetic (sum S.toList).V Y 1 := by
  letI := B.M.t1
  obtain ⟨hx,ha,hq⟩ := h
  have ht : (sum L).V.data.e (point x) < (sum L).V.data.e Y := by rw [Variation.source_defect_point];omega
  obtain ⟨S,hs,hn,hS⟩ := PairLoss.select_drop (B:=B) L (singleton_subset_iff.mpr hx) ht
  rw [Variation.source_defect_point] at hS
  have h₀ : 0 ≤ sdim (point x) := Int.natCast_nonneg _
  exact ⟨S,hs,by omega,hx,ha,by omega⟩

theorem short_dense (L : List W) (hd : sdim Y ≤ n) (h : PointExcess.Dense arithmetic (sum L).V Y 1) :
    ∃ K : List W, K.Nodup ∧ K ⊆ L ∧ K.length ≤ 2 * (n+1) ∧ PointExcess.Dense arithmetic (sum K).V Y 1 :=
  select_dense (B:=B) L (fun K => PointExcess.drops arithmetic (sum K).V Y 1) h
    (fun _ hx => select_point L hd hx)

end
end ZilberPink.Coordinates.IrreducibleFactors
