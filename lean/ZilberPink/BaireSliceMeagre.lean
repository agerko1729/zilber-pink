import ZilberPink.BaireSliceBasis

/-!
# The meagre-set direction of the Kuratowski–Ulam theorem
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open TopologicalSpace
namespace Slices
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem meagre_sections [SecondCountableTopology Y] {S : Set (X × Y)} (h : IsMeagre S) :
    IsMeagre {x | ¬ IsMeagre ((fun y => (x,y)) ⁻¹' S)} := by
  obtain ⟨B,hB,hc,hs⟩ := isMeagre_iff_countable_union_isNowhereDense.mp h
  let K := fun U : Set (X × Y) => {x | ¬ IsNowhereDense ((fun y => (x,y)) ⁻¹' closure U)}
  have hu : IsMeagre (⋃ U ∈ B, K U) := isMeagre_biUnion hc fun U hU =>
    meagre_bad_closed isClosed_closure (by simpa only [IsNowhereDense,closure_closure] using hB U hU)
  apply hu.mono
  intro x hx
  by_contra hn
  have hv (U : Set (X × Y)) (hU : U ∈ B) : IsMeagre ((fun y => (x,y)) ⁻¹' closure U) := by
    apply IsNowhereDense.isMeagre
    by_contra hw
    exact hn (mem_iUnion₂.mpr ⟨U,hU,hw⟩)
  apply hx
  apply (isMeagre_biUnion hc hv).mono
  intro y hy
  obtain ⟨U,hU,hu⟩ := hs hy
  exact mem_iUnion₂.mpr ⟨U,hU,subset_closure hu⟩

end Slices
end
end ZilberPink.Coordinates
