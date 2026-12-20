import ZilberPink.SmoothPiece

/-! A frequently visited algebraic piece with smooth coordinates. -/

namespace ZilberPink.PlaneBranch

open Coordinates Set Function Filter
open scoped Topology
noncomputable section

open TopologicalSpace
variable {T : Type} {l : Filter T} {A : ModelObj} {u : T → A.X}

theorem exists_frequent_piece {C U : Set A.X} (hc : IsClosed C) (ho : IsOpen U)
    (hfr : ∃ᶠ t in l, u t ∈ C ∩ U) :
    ∃ (Y : Subvariety A.X) (B : SmoothPiece A Y), range B.val ⊆ C ∩ U ∧ ∃ᶠ t in l, u t ∈ range B.val := by
  letI := A.M.noetherian
  let H := {D : Closeds A.X | (D : Set A.X) ⊆ C ∧ ∃ᶠ t in l, u t ∈ (D : Set A.X) ∩ U}
  obtain ⟨D,⟨hs,hd⟩,hm⟩ := wellFounded_lt.has_min H ⟨⟨C,hc⟩,Subset.rfl,hfr⟩
  have visit {W : Set A.X} (hw : IsOpen W) (hn : ((D : Set A.X) ∩ W).Nonempty) :
      ∀ᶠ t in l, u t ∈ (D : Set A.X) ∩ U → u t ∈ W := by
    let E : Closeds A.X := ⟨(D : Set A.X) ∩ Wᶜ,D.isClosed.inter hw.isClosed_compl⟩
    have he : E < D := by
      obtain ⟨x,hx,hy⟩ := hn
      exact lt_of_le_of_ne inter_subset_left (fun h => (h.ge hx).2 hy)
    have hv : ¬ ∃ᶠ t in l, u t ∈ (E : Set A.X) ∩ U :=
      fun hg => hm E ⟨inter_subset_left.trans hs,hg⟩ he
    exact (not_frequently.mp hv).mono fun _ ht hg => by_contra fun h => ht ⟨⟨hg.1,h⟩,hg.2⟩
  have hir : IsIrreducible (D : Set A.X) := by
    obtain ⟨t,ht,_⟩ := hd.exists
    refine ⟨⟨u t,ht⟩,fun V W hV hW hn hn' => ?_⟩
    obtain ⟨s,h₁,h₂,h₃⟩ := (hd.and_eventually ((visit hV hn).and (visit hW hn'))).exists
    exact ⟨u s,h₁.1,h₂ h₁,h₃ h₁⟩
  let Y : Subvariety A.X := ⟨D,hir,D.isClosed⟩
  let V := A.M.goodCoordinates Y (Order.height Y).toNat
  have hv : IsOpen V := A.M.isOpen_goodCoordinates ..
  let W := V ∩ U
  have hw : IsOpen W := hv.inter ho
  have hf : ∃ᶠ t in l, u t ∈ W ∩ (Y : Set A.X) := by
    have hx : ((D : Set A.X) ∩ V).Nonempty := by
      rw [inter_comm];exact A.M.exists_goodCoordinates Y
    exact (hd.and_eventually (visit hv hx)).mono fun _ h => ⟨⟨h.2 h.1,h.1.2⟩,h.1.1⟩
  obtain ⟨t,ht⟩ := hf.exists
  letI := Subtype.irreducibleSpace (SmoothPiece.irreducible_open hw ⟨u t,ht⟩)
  let B : ModelObj := ⟨_,A.n,A.M.onOpenClosed hw Y.isClosed,
    (A.M.smooth_on_goodCoordinates hw (inter_subset_left.trans inter_subset_left)).smooth⟩
  let F : SmoothPiece A Y := ⟨B,Subtype.val,(A.M.sameCoordinates_onOpenClosed hw Y.isClosed).regular,
    Topology.IsEmbedding.subtypeVal,W,hw,Subtype.range_val⟩
  refine ⟨Y,F,?_,?_⟩
  · rw [F.range_val];exact fun _ h => ⟨hs h.2,h.1.2⟩
  rw [F.range_val];exact hf

end
end ZilberPink.PlaneBranch
