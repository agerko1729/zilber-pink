import ZilberPink.PeriodCorner

/-!
# An ultrafilter respecting open constraints and avoiding nowhere dense sets
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ArcResolution

variable {X : Type} [TopologicalSpace X] (F : Ultrafilter X)

private def openDense : Filter X where
  sets := {S | ∃ U ∈ (F : Filter _), IsOpen U ∧ ∃ V, IsOpen V ∧ Dense V ∧ U ∩ V ⊆ S}
  univ_sets := ⟨univ,univ_mem,isOpen_univ,univ,isOpen_univ,dense_univ,subset_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨U,hu,ho,V,hv,hd,hs⟩ ht
    exact ⟨U,hu,ho,V,hv,hd,hs.trans ht⟩
  inter_sets := by
    rintro _ _ ⟨U,hu,ho,V,hv,hd,hs⟩ ⟨W,hw,ho',A,ha,he,ht⟩
    refine ⟨U ∩ W,inter_mem hu hw,ho.inter ho',V ∩ A,hv.inter ha,hd.inter_of_isOpen_left he hv,?_⟩
    exact fun _ h => ⟨hs ⟨h.1.1,h.2.1⟩,ht ⟨h.1.2,h.2.2⟩⟩

theorem exists_open_ultra : ∃ H : Ultrafilter X, (∀ U ∈ F, IsOpen U → U ∈ H) ∧
    ∀ K ∈ H, IsClosed K → K ∈ F ∧ (interior K).Nonempty := by
  haveI : NeBot (openDense F) := neBot_iff.mpr (by
    intro he
    have hn : ∅ ∈ openDense F := by rw [he]; exact mem_bot
    obtain ⟨U,hu,ho,V,hv,hd,hs⟩ := hn
    obtain ⟨x,hx,h'x⟩ := hd.exists_mem_open ho (Filter.nonempty_of_mem hu)
    exact hs ⟨h'x,hx⟩)
  let H := Ultrafilter.of (openDense F)
  have hh : (H : Filter X) ≤ openDense F := Ultrafilter.of_le _
  have ho : ∀ U ∈ F, IsOpen U → U ∈ H := fun _ h h' =>
    hh ⟨_,h,h',univ,isOpen_univ,dense_univ,inter_subset_left⟩
  refine ⟨H,ho,fun K hk hc => ?_⟩
  have hn : Kᶜ ∉ H := fun h => (Filter.nonempty_of_mem (inter_mem h hk)).elim fun _ h => h.1 h.2
  refine ⟨(F.mem_or_compl_mem K).resolve_right (fun h => hn (ho _ h hc.isOpen_compl)),?_⟩
  by_contra he
  have hd : Dense Kᶜ := by rw [dense_iff_closure_eq,closure_compl,not_nonempty_iff_eq_empty.mp he,compl_empty]
  exact hn (hh ⟨univ,univ_mem,isOpen_univ,_,hc.isOpen_compl,hd,inter_subset_right⟩)

end ArcResolution
end
end ZilberPink.Coordinates
