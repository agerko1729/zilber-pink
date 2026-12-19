import ZilberPink.PeriodClassOpen
import ZilberPink.GenericSliceWitnesses

/-!
# Omitted period classes have strictly smaller period dimension
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r)

variable {z : A.X} {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)
  (hl : V.DomainLevel A.smooth z Γ) {U : Set A.X} (ho : IsOpen U) (hn : U.Nonempty)

include hl ho hn

theorem period_lt_of_missed {Y : Subvariety A.X} (hy : (Y : Set A.X) ⊆ closure ((V.represented hg U)ᶜ)) :
    V.data.p Y < V.data.p (whole A.X) := by
  letI := A.M.noetherian
  let H := (V.represented hg U)ᶜ
  obtain ⟨Z,hZ,hle⟩ := exists_maximal_inside (show IsClosed (closure H) from isClosed_closure) hy
  apply lt_of_le_of_lt (V.period_mono hle)
  by_contra! hp
  obtain ⟨O,hO,⟨x,hx,hxO⟩,hr⟩ := V.open_represented hg hl hp ho hn
  obtain ⟨y,hyO,hyH,hyZ⟩ := mem_closure_iff.mp (GenericSlice.dense_in_component hZ hx) O hO hxO
  exact hyH (hr ⟨hyZ,hyO⟩)

/-- This bounds the omitted part of the actual period image, even
when the deleted subset itself has full period dimension. -/
theorem missed_period_cover :
    ∃ S : Set (Subvariety A.X), S.Finite ∧ (∀ Y ∈ S, V.data.p Y < V.data.p (whole A.X)) ∧
      (V.represented hg U)ᶜ ⊆ ⋃ Y ∈ S, (Y : Set A.X) := by
  letI := A.M.noetherian
  let H := (V.represented hg U)ᶜ
  have hc : IsClosed (closure H) := isClosed_closure
  refine ⟨maximalMembers (inside (closure H)),finite_maximalMembers_inside hc,
    fun _ h => V.period_lt_of_missed hg hl ho hn h.1,fun x hx => ?_⟩
  obtain ⟨Y,hY,hle⟩ := exists_maximal_inside hc (Z := ZilberPink.point x) (singleton_subset_iff.mpr (subset_closure hx))
  exact mem_iUnion₂.mpr ⟨Y,hY,hle (mem_singleton x)⟩

end Variation
end
end ZilberPink.Coordinates
