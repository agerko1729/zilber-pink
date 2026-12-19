import ZilberPink.DenseOptima

/-!
# A finite cover by prescribed dense open pieces of irreducible subvarieties
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open TopologicalSpace
variable {A : ModelObj}

theorem SmoothPiece.finite_cover (P : ∀ Y : Subvariety A.X, SmoothPiece A Y) (Y : Subvariety A.X) :
    ∃ D : Set (Subvariety A.X), D.Finite ∧ (∀ Z ∈ D, Z ≤ Y) ∧
      ∀ x ∈ (Y : Set A.X), ∃ Z ∈ D, x ∈ range (P Z).val := by
  letI := A.M.noetherian
  letI : WellFoundedLT (Subvariety A.X) :=
    StrictMono.wellFoundedLT (f := fun Z : Subvariety A.X => (⟨Z,Z.isClosed⟩ : Closeds A.X))
      (fun _ _ hlt => hlt)
  have wf : WellFounded ((· < ·) : Subvariety A.X → Subvariety A.X → Prop) := wellFounded_lt
  induction Y using wf.induction with
  | h Y ih =>
    let S := (Y : Set A.X) ∩ (P Y).Uᶜ
    have hc : IsClosed S := Y.isClosed.inter (P Y).isOpen.isClosed_compl
    have hs : S ⊂ (Y : Set A.X) := by
      obtain ⟨x,hx,hy⟩ := (P Y).nonempty
      exact lt_of_le_of_ne inter_subset_left fun hh => (hh.ge hy).2 hx
    let B := maximalMembers (inside S)
    letI : Finite B := (finite_maximalMembers_inside hc).to_subtype
    have hb (Z : B) : Z.val < Y := show (Z.val : Set A.X) ⊂ Y from lt_of_le_of_lt Z.property.1 hs
    choose H hf he hh using fun Z : B => ih Z.val (hb Z)
    refine ⟨insert Y (⋃ Z, H Z),(finite_iUnion hf).insert _,?_,?_⟩
    · rintro W (rfl | hw)
      · exact le_rfl
      obtain ⟨Z,hZ⟩ := mem_iUnion.mp hw
      exact (he Z _ hZ).trans (hb Z).le
    intro x hx
    by_cases h : x ∈ (P Y).U
    · exact ⟨Y,mem_insert _ _,(P Y).range_val.symm ▸ ⟨h,hx⟩⟩
    obtain ⟨Z,hZ,hxZ⟩ := exists_maximal_inside hc (Z := ZilberPink.point x) (singleton_subset_iff.mpr ⟨hx,h⟩)
    obtain ⟨W,hW,hw⟩ := hh ⟨Z,hZ⟩ x (hxZ (mem_singleton x))
    exact ⟨W,mem_insert_of_mem _ (mem_iUnion_of_mem ⟨Z,hZ⟩ hW),hw⟩
end
end ZilberPink.Coordinates
