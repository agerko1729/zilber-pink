import ZilberPink.DenseOptima
import ZilberPink.ABZArithmetic
import ZilberPink.ArithmeticSpreadDimension

/-!
# Passing from arithmetic dense pieces to arithmetic closed inputs
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open TopologicalSpace
variable {A : ModelObj} {r : ℕ} (V : Variation A.M r)

/-- The complement of the chosen piece must be arithmetic. Smaller components
can then be tested again. No descent of optima is presumed. -/
theorem Variation.arithmeticOptimaFinite_of_pieces (hA : A.M.StableOverAlgebraics)
    (h : ∀ Y : Subvariety A.X, Chow.DefinedOverAlgebraics A.M.chow (Y : Set A.X) →
      ∃ P : SmoothPiece A Y, (∀ σ, MapsTo (hA.act σ) (range P.val) (range P.val)) ∧
      (optima (V.pullback P.regular).data.e (inside univ)).Finite) : V.ArithmeticOptimaFinite := by
  letI := A.M.noetherian
  letI : WellFoundedLT (Subvariety A.X) :=
    StrictMono.wellFoundedLT (f := fun Y : Subvariety A.X => (⟨Y,Y.isClosed⟩ : Closeds A.X))
      (fun _ _ hlt => hlt)
  have he (Y : Subvariety A.X) :
      Chow.DefinedOverAlgebraics A.M.chow (Y : Set A.X) → FiniteWith V.data.e (fun _ => True) (Y : Set A.X) := by
    have wf : WellFounded ((· < ·) : Subvariety A.X → Subvariety A.X → Prop) := wellFounded_lt
    induction Y using wf.induction with
    | h Y ih =>
      intro hy
      obtain ⟨P,hi,hp⟩ := h Y hy
      let D := (Y : Set A.X) ∩ P.Uᶜ
      have hd : D ⊂ (Y : Set A.X) := by
        obtain ⟨x,hx,hy⟩ := P.nonempty
        exact lt_of_le_of_ne inter_subset_left fun hh => (hh.ge hy).2 hx
      have hc : IsClosed D := Y.isClosed.inter P.isOpen.isClosed_compl
      have ha : Chow.DefinedOverAlgebraics A.M.chow D := by
        apply hA.defined_of_mapsTo hc
        intro σ x hx
        have hz : hA.act σ x ∈ (Y : Set A.X) := by
          rw [← (hA.definedOverAlgebraics_iff_invariant Y.isClosed).mp hy σ]
          exact ⟨x,hx.1,rfl⟩
        have hn : x ∉ range P.val := by rw [P.range_val]; exact fun h => hx.2 h.1
        exact ⟨hz,fun hu => hA.mapsTo_compl hi σ hn (P.range_val.symm ▸ ⟨hu,hz⟩)⟩
      have hf : FiniteWith V.data.e (fun _ => True) D :=
        .of_components hc
          (fun W hW => ih W (show (W : Set A.X) ⊂ Y from lt_of_le_of_lt hW.1 hd)
            (hA.component_defined hc ha hW))
      refine ⟨(hf.1.union (P.finite_meeting V hp)).subset ?_,fun _ _ => trivial⟩
      intro Z hZ
      by_cases hn : ((Z : Set A.X) ∩ P.U).Nonempty
      · exact Or.inr ⟨hZ,hn⟩
      exact Or.inl (optimal_restrict hZ (fun x hx => ⟨hZ.1 hx,fun h => hn ⟨x,hx,h⟩⟩) hd.le)
  intro D ha
  have hc := A.M.isClosed_of_described (Chow.described_of_definedOverAlgebraics
    (A.M.coordinates_pos (Classical.arbitrary A.X)) ha)
  exact (FiniteWith.of_components hc (fun Y hY => he Y (hA.component_defined hc ha hY))).1
end
end ZilberPink.Coordinates
