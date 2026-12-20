import ZilberPink.LowFamilyMeagre

/-!
# Empty interior of product sections outside a meagre set
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open TopologicalSpace
namespace Slices
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

variable {S : Set (X × Y)}

def covers (S : Set (X × Y)) (U : Set Y) : Set X := {x | ∀ y ∈ U, (x,y) ∈ S}

theorem nowhere_covers (hc : IsClosed S) (hs : IsNowhereDense S) (U : Set Y)
    (ho : IsOpen U) (hu : U.Nonempty) : IsNowhereDense (covers S U) := by
  have he : covers S U = ⋂ y ∈ U, (fun x => (x,y)) ⁻¹' S := by ext; simp [covers]
  have hf : IsClosed (covers S U) := by
    rw [he]
    exact isClosed_iInter fun y => isClosed_iInter fun _ => hc.preimage (continuous_id.prodMk continuous_const)
  rw [IsNowhereDense,hf.closure_eq]
  rw [IsNowhereDense,hc.closure_eq] at hs
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨y,hy⟩ := hu
  have hk : (interior (covers S U)) ×ˢ U ⊆ S := fun z hz => interior_subset hz.1 z.2 hz.2
  have ha : (x,y) ∈ interior S := interior_maximal hk (isOpen_interior.prod ho) ⟨hx,hy⟩
  rw [hs] at ha
  exact ha

theorem meagre_bad_closed [SecondCountableTopology Y] (hc : IsClosed S) (hs : IsNowhereDense S) :
    IsMeagre {x | ¬ IsNowhereDense ((fun y => (x,y)) ⁻¹' S)} := by
  let B := {U ∈ countableBasis Y | U.Nonempty}
  have hB : B.Countable := (countable_countableBasis Y).mono fun _ h => h.1
  have hm : IsMeagre (⋃ U ∈ B, covers S U) :=
    isMeagre_biUnion hB (fun U hU => (nowhere_covers hc hs U (isOpen_of_mem_countableBasis hU.1) hU.2).isMeagre)
  apply hm.mono
  intro x hx
  have ht : IsClosed ((fun y => (x,y)) ⁻¹' S) := hc.preimage (continuous_const.prodMk continuous_id)
  change ¬ IsNowhereDense _ at hx
  rw [IsNowhereDense,ht.closure_eq] at hx
  obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr hx
  obtain ⟨U,hU,hy,hsub⟩ := (isBasis_countableBasis Y).mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  exact mem_iUnion₂.mpr ⟨U,⟨hU,y,hy⟩,hsub⟩

end Slices
end
end ZilberPink.Coordinates
