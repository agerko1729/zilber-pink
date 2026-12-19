import ZilberPink.SurjectiveLift
import ZilberPink.DenseOptima
import ZilberPink.SpreadRetraction

/-!
# Testing numerical finiteness on dominating smooth models

Each closed irreducible subvariety may use a different
smooth model with dense image in it. No relative dimension
or covering hypothesis is imposed on these models.
-/

namespace ZilberPink.Coordinates

open Set Function ProjectiveModel
noncomputable section

variable {A B : ModelObj} {f : B.X → A.X} {Y : Subvariety A.X}

theorem SmoothPiece.dense_preimage (P : SmoothPiece A Y) (he : closure (range f) = (Y : Set A.X)) :
    Dense (P.val ⁻¹' range f) := by
  intro t
  rw [mem_closure_iff]
  intro O ho ht
  obtain ⟨U,hU,rfl⟩ := P.embedding.isInducing.isOpen_iff.mp ho
  have hy : P.val t ∈ P.U ∩ (Y : Set A.X) := P.range_val ▸ mem_range_self t
  have hd : P.val t ∈ closure (range f) := he.symm ▸ hy.2
  obtain ⟨a,⟨ha,ha'⟩,hb⟩ := mem_closure_iff.mp hd (U ∩ P.U) (hU.inter P.isOpen) ⟨ht,hy.1⟩
  have hc : a ∈ range P.val := P.range_val.symm ▸ ⟨ha',he ▸ subset_closure hb⟩
  obtain ⟨w,rfl⟩ := hc
  exact ⟨w,ha,hb⟩

variable {r : ℕ} (V : Variation A.M r) (hf : B.M.RegularInCharts A.M f)

theorem Variation.exists_finite_piece_of_dominating (he : closure (range f) = (Y : Set A.X))
    (h : (V.pullback hf).FiniteOptima) : ∃ P : SmoothPiece A Y, (V.pullback P.regular).FiniteOptima := by
  obtain ⟨P⟩ := A.exists_smoothPiece Y
  obtain ⟨C,u,v,hu,hv,hd,hc⟩ := hf.exists_dominant_lift_of_dense P.regular (P.dense_preimage he)
  obtain ⟨R⟩ := hv.exists_multisection hd
  let Q := P.refineOpen R.piece
  have ht : (V.pullback hf).pullback (hu.comp R.regular) = (V.pullback Q.regular).pullback R.map :=
    V.pullback_comp_eq hf (hu.comp R.regular) (Q.regular.comp R.map) (funext fun t => congrFun hc (R.g t))
  refine ⟨Q,Variation.FiniteOptima.of_finite_fibers R.map Q.B.smooth R.onto_finite.1 R.onto_finite.2 ?_⟩
  exact ht ▸ h.regular_pullback (hu.comp R.regular) B.smooth

theorem Variation.finiteOptima_iff_dominating_models :
    V.FiniteOptima ↔ ∀ Y : Subvariety A.X, ∃ (C : ModelObj) (g : C.X → A.X) (hg : C.M.RegularInCharts A.M g),
      closure (range g) = (Y : Set A.X) ∧ (V.pullback hg).FiniteOptima := by
  constructor
  · intro h Y
    obtain ⟨P⟩ := A.exists_smoothPiece Y
    exact ⟨P.B,P.val,P.regular,P.closure_range,h.regular_pullback P.regular A.smooth⟩
  intro h
  apply V.finiteOptima_of_pieces
  intro Y
  obtain ⟨C,g,hg,he,hc⟩ := h Y
  obtain ⟨P,hP⟩ := V.exists_finite_piece_of_dominating hg he hc
  exact ⟨P,hP _ isClosed_univ⟩

end
end ZilberPink.Coordinates
