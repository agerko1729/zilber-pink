import ZilberPink.SmoothPiece
import ZilberPink.ABZComponents
import ZilberPink.CFTransfer
import ZilberPink.EACover

/-!
# Reducing finiteness on arbitrary inputs to dense opens

Optima meeting a smooth open of their input come from
that open. Optima that miss it lie in a smaller closed
input. No uniform choice of the open is necessary.
-/

namespace ZilberPink.Coordinates

open Set TopologicalSpace

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r)

theorem SmoothPiece.finite_meeting {Y : Subvariety A.X} (P : SmoothPiece A Y)
    (hf : (optima (V.pullback P.regular).data.e (inside univ)).Finite) :
    {Z ∈ optima V.data.e (inside (Y : Set A.X)) | ((Z : Set A.X) ∩ P.U).Nonempty}.Finite := by
  let d := A.label V.data.e
  have hd : d ∘ Graph.embedding P.embedding = (V.pullback P.regular).data.e := by
    funext Z
    change A.label V.data.e (P.regular.imageClosure Z : Set A.X) = _
    rw [A.label_apply]
    change V.data.a (P.regular.imageClosure Z) - sdim (P.regular.imageClosure Z) =
      (V.pullback P.regular).data.a Z - sdim Z
    rw [(V.pullback_ranks P.regular A.smooth Z).2,P.regular.sdim_imageClosure_eq_of_injOn Z P.embedding.injective.injOn]
  have hg := Graph.image_optima P.embedding P.locallyClosed isClosed_univ d
  rw [hd,image_univ,P.closure_range,← A.image_inside,optima_on_image,
    show d ∘ A.sets = V.data.e from funext fun Z => A.label_apply _ Z] at hg
  refine (hf.image P.regular.imageClosure).subset ?_
  rintro Z ⟨hZ,x,hx,hu⟩
  have hmeet : ((Z : Set A.X) ∩ range P.val).Nonempty := by
    rw [P.range_val]
    exact ⟨x,hx,hu,hZ.1 hx⟩
  obtain ⟨W,hW,he⟩ := hg.symm.subset ⟨mem_image_of_mem A.sets hZ,hmeet⟩
  exact ⟨W,hW,SetLike.coe_injective he⟩

theorem Variation.finiteOptima_of_pieces
    (h : ∀ Y : Subvariety A.X, ∃ P : SmoothPiece A Y,
      (optima (V.pullback P.regular).data.e (inside univ)).Finite) : V.FiniteOptima := by
  letI := A.M.noetherian
  letI : WellFoundedLT (Subvariety A.X) :=
    StrictMono.wellFoundedLT (f := fun Y : Subvariety A.X => (⟨Y,Y.isClosed⟩ : Closeds A.X))
      (fun _ _ hlt => hlt)
  have he (Y : Subvariety A.X) : FiniteWith V.data.e (fun _ => True) (Y : Set A.X) := by
    have wf : WellFounded ((· < ·) : Subvariety A.X → Subvariety A.X → Prop) := wellFounded_lt
    induction Y using wf.induction with
    | h Y ih =>
      obtain ⟨P,hp⟩ := h Y
      let D := (Y : Set A.X) ∩ P.Uᶜ
      have hd : D ⊂ (Y : Set A.X) := by
        obtain ⟨x,hx,hy⟩ := P.nonempty
        exact lt_of_le_of_ne inter_subset_left fun hh => (hh.ge hy).2 hx
      have hf : FiniteWith V.data.e (fun _ => True) D :=
        .of_components (Y.isClosed.inter P.isOpen.isClosed_compl)
          (fun W hW => ih W (show (W : Set A.X) ⊂ Y from lt_of_le_of_lt hW.1 hd))
      refine ⟨(hf.1.union (P.finite_meeting V hp)).subset ?_,fun _ _ => trivial⟩
      intro Z hZ
      by_cases hn : ((Z : Set A.X) ∩ P.U).Nonempty
      · exact Or.inr ⟨hZ,hn⟩
      exact Or.inl (optimal_restrict hZ (fun x hx => ⟨hZ.1 hx,fun h => hn ⟨x,hx,h⟩⟩) hd.le)
  exact fun _ h => (FiniteWith.of_components h (fun Y _ => he Y)).1

theorem Variation.finiteOptima_of_dense_pullbacks
    (h : ∀ (B : ModelObj) (f : B.X → A.X) (hf : B.M.RegularInCharts A.M f),
      ∃ P : SmoothPiece B (whole B.X),
        (optima ((V.pullback hf).pullback P.regular).data.e (inside univ)).Finite) : V.FiniteOptima := by
  apply V.finiteOptima_of_pieces
  intro Y
  obtain ⟨P⟩ := A.exists_smoothPiece Y
  obtain ⟨Q,hQ⟩ := h P.B P.val P.regular
  exact ⟨P.refineOpen Q,hQ⟩

theorem Variation.finiteOptima_of_dense_covers
    (h : ∀ (B : ModelObj) (f : B.X → A.X) (hf : B.M.RegularInCharts A.M f),
      ∃ (P : SmoothPiece B (whole B.X)) (C : ModelObj) (g : C.X → P.B.X) (hg : C.M.RegularInCharts P.B.M g),
        Function.Surjective g ∧ (∀ x, (g ⁻¹' {x}).Finite) ∧
          (((V.pullback hf).pullback P.regular).pullback hg).FiniteOptima) : V.FiniteOptima := by
  apply V.finiteOptima_of_dense_pullbacks
  intro B f hf
  obtain ⟨P,C,g,hg,h₁,h₂,h₃⟩ := h B f hf
  exact ⟨P,Variation.FiniteOptima.of_finite_fibers hg P.B.smooth h₁ h₂ h₃ _ isClosed_univ⟩

end ZilberPink.Coordinates
