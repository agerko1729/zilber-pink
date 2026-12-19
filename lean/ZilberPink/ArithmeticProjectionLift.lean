import ZilberPink.ArithmeticProjectionStratum

/-!
# Transfer of optimal finiteness from projected arithmetic strata
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {A : ModelObj} {Y Z : Subvariety A.X} {r : ℕ} (V : Variation A.M r)

theorem SmoothPiece.finite_dominating (P : SmoothPiece A Z) (hle : Y ≤ Z)
    (hy : ((Y : Set A.X) ∩ range P.val).Nonempty) (h : (V.pullback P.regular).FiniteOptima) :
    ∃ (B : ModelObj) (f : B.X → A.X) (hf : B.M.RegularInCharts A.M f),
      closure (range f) = (Y : Set A.X) ∧ (V.pullback hf).FiniteOptima := by
  have hm := Graph.image_inside P.embedding P.locallyClosed isClosed_univ
  rw [image_univ,P.closure_range] at hm
  obtain ⟨W,_,he⟩ := hm.ge (show (Y : Set A.X) ∈ _ from ⟨⟨Y.isIrreducible,Y.isClosed,hle⟩,hy⟩)
  obtain ⟨Q⟩ := P.B.exists_smoothPiece W
  refine ⟨Q.B,P.val ∘ Q.val,P.regular.comp Q.regular,?_,?_⟩
  · change closure (P.val '' (W : Set P.B.X)) = _ at he
    rw [range_comp,← he,← Q.closure_range]
    exact subset_antisymm (closure_mono (image_mono subset_closure))
      (closure_minimal (image_closure_subset_closure_image P.regular.continuous) isClosed_closure)
  rw [← V.pullback_comp_eq P.regular Q.regular (P.regular.comp Q.regular) rfl]
  exact h.regular_pullback Q.regular P.B.smooth

/-- It suffices to test one invariant open in the envelope of each input.
No invariance of the original variation or input is assumed. -/
theorem Variation.finiteOptima_of_arithmetic_pieces (hA : A.M.StableOverAlgebraics)
    (h : ∀ Y : Subvariety A.X, ∃ P : SmoothPiece A (hA.envelope Y),
      (∀ σ, MapsTo (hA.act σ) (range P.val) (range P.val)) ∧ (V.pullback P.regular).FiniteOptima) :
    V.FiniteOptima := by
  apply V.finiteOptima_iff_dominating_models.mpr
  intro Y
  obtain ⟨P,hi,hf⟩ := h Y
  exact P.finite_dominating V (hA.le_envelope Y) (meets_envelope_piece hA Y P hi) hf
end
end ZilberPink.Coordinates
