import ZilberPink.SmoothPiece
import ZilberPink.ProjectiveTopology

/-!
# Finite smooth parametrizations of locally closed subsets
-/

namespace ZilberPink.Coordinates.ModelObj

open Set TopologicalSpace Function
noncomputable section

variable (A : ModelObj)

def SmoothImage (S : Set A.X) : Prop :=
  IsLocallyClosed S ∧ ∃ (B : ModelObj) (f : B.X → A.X),
    B.M.RegularInCharts A.M f ∧ range f = S

private def Stratified (S : Set A.X) : Prop :=
  ∃ R : Set (Set A.X), R.Finite ∧ (∀ T ∈ R, A.SmoothImage T) ∧ ⋃₀ R = S

private theorem stratified_iUnion {ι : Type} [Finite ι] {F : ι → Set A.X}
    (h : ∀ i, Stratified A (F i)) : Stratified A (⋃ i, F i) := by
  choose R hr hs he using h
  refine ⟨⋃ i, R i,finite_iUnion hr,?_,?_⟩
  · intro T hT
    obtain ⟨i,hi⟩ := mem_iUnion.mp hT
    exact hs i T hi
  ext x
  simp only [mem_sUnion,mem_iUnion,← he]
  aesop

private theorem stratified_of_isOpen {U : Set A.X} (ho : IsOpen U) :
    ∀ Y : Subvariety A.X, Stratified A (U ∩ (Y : Set A.X)) := by
  letI := A.M.noetherian
  letI : WellFoundedLT (Subvariety A.X) :=
    StrictMono.wellFoundedLT (f := fun Y : Subvariety A.X => (⟨Y,Y.isClosed⟩ : Closeds A.X))
      (fun _ _ h => h)
  have wf : WellFounded ((· < ·) : Subvariety A.X → Subvariety A.X → Prop) := wellFounded_lt
  intro Y
  induction Y using wf.induction with
  | h Y ih =>
    by_cases he : (U ∩ (Y : Set A.X)).Nonempty
    swap
    · exact ⟨∅,finite_empty,by simp,by rw [sUnion_empty,not_nonempty_iff_eq_empty.mp he]⟩
    let V := U ∩ A.M.goodCoordinates Y (Order.height Y).toNat
    have hv : IsOpen V := ho.inter (A.M.isOpen_goodCoordinates _ _)
    have hn : (V ∩ (Y : Set A.X)).Nonempty := by
      rw [inter_comm]
      exact Y.isIrreducible.2 _ _ ho (A.M.isOpen_goodCoordinates _ _)
        (inter_comm _ _ ▸ he) (inter_comm _ _ ▸ A.M.exists_goodCoordinates Y)
    have hs : A.SmoothImage (V ∩ (Y : Set A.X)) := by
      letI := Subtype.irreducibleSpace (SmoothPiece.irreducible_open hv hn)
      let B : ModelObj := ⟨_,A.n,A.M.onOpenClosed hv Y.isClosed,
        (A.M.smooth_on_goodCoordinates hv (fun _ hx => hx.1.2)).smooth⟩
      exact ⟨hv.isLocallyClosed.inter Y.isClosed.isLocallyClosed,B,Subtype.val,
        (A.M.sameCoordinates_onOpenClosed hv Y.isClosed).regular,Subtype.range_val⟩
    obtain ⟨T,hT,hc,hi,ht⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible
      (Y.isClosed.inter hv.isClosed_compl)
    letI := hT.to_subtype
    let W (t : T) : Subvariety A.X := ⟨t.val,hi _ t.property,hc _ t.property⟩
    have hw (t : T) : W t < Y := by
      have h : t.val ⊆ (Y : Set A.X) ∩ Vᶜ := ht.symm ▸ subset_sUnion_of_mem t.property
      obtain ⟨x,hx,hy⟩ := hn
      exact lt_iff_le_not_ge.mpr ⟨h.trans inter_subset_left,fun h' => (h (h' hy)).2 hx⟩
    obtain ⟨R,hR,hs',he'⟩ := stratified_iUnion A (fun t => ih (W t) (hw t))
    refine ⟨insert (V ∩ (Y : Set A.X)) R,hR.insert _,?_,?_⟩
    · rintro _ (rfl|h)
      · exact hs
      exact hs' _ h
    rw [sUnion_insert,he',← inter_iUnion]
    change _ ∪ (U ∩ ⋃ t : T, t.val) = _
    rw [← sUnion_eq_iUnion,← ht]
    ext x
    change (x ∈ U ∧ _) ∧ _ ∨ _ ∧ _ ∧ ¬ (x ∈ U ∧ _) ↔ _ ∧ _
    tauto

theorem smooth_images {ι : Type} [Finite ι] (U C : ι → Set A.X)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, IsClosed (C i)) :
    ∃ R : Set (Set A.X), R.Finite ∧ (∀ T ∈ R, A.SmoothImage T) ∧ ⋃₀ R = ⋃ i, U i ∩ C i := by
  letI := A.M.noetherian
  apply stratified_iUnion
  intro i
  obtain ⟨T,ht,hc',hi,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible (hc i)
  letI := ht.to_subtype
  rw [he,sUnion_eq_iUnion,inter_iUnion]
  exact stratified_iUnion A (fun t : T => stratified_of_isOpen A (ho i) ⟨t.val,hi _ t.property,hc' _ t.property⟩)

end
end ZilberPink.Coordinates.ModelObj
