import ZilberPink.DenseOptima
import ZilberPink.ABZExceptional
import ZilberPink.FaithfulPiece
import ZilberPink.CoverCharacter

/-!
# Restricting realization questions to faithful spreads

This is a reduction to existence of arithmetic comparisons
and finiteness on powers of the comparing system. The
topological hypothesis on the chosen open is automatic.
-/

namespace ZilberPink.Coordinates

open Set

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r)

theorem Variation.finiteOptima_iff_faithful_pullbacks :
    V.FiniteOptima ↔ ∀ (B : ModelObj) (f : B.X → A.X) (hf : B.M.RegularInCharts A.M f),
      (∀ z, Nonempty (FaithfulSpread B z)) → (optima (V.pullback hf).data.e (inside univ)).Finite := by
  constructor
  · exact fun h B f hf _ => h.regular_pullback hf A.smooth _ isClosed_univ
  intro h
  apply V.finiteOptima_of_dense_pullbacks
  intro B f hf
  obtain ⟨P,hP⟩ := B.exists_faithful_piece
  exact ⟨P,h P.B _ (hf.comp P.regular) hP⟩

theorem Variation.finiteOptima_of_faithful_comparisons
    (h : ∀ (B : ModelObj) (f : B.X → A.X) (hf : B.M.RegularInCharts A.M f),
      (∀ z, Nonempty (FaithfulSpread B z)) →
        ∃ R : (V.pullback hf).MovingLoopRealization B.smooth, R.B.ArithmeticJointFinite R.W) :
    V.FiniteOptima := by
  apply V.finiteOptima_iff_faithful_pullbacks.mpr
  intro B f hf hp
  obtain ⟨R,hR⟩ := h B f hf hp
  exact R.finiteOptima hR _ isClosed_univ

theorem Variation.finiteOptima_of_faithful_characters
    (h : ∀ (B : ModelObj) (f : B.X → A.X) (hf : B.M.RegularInCharts A.M f),
      (∀ z, Nonempty (FaithfulSpread B z)) →
        ∃ R : CoverCharacter (V.pullback hf), R.B.ArithmeticJointFinite R.W) :
    V.FiniteOptima := by
  apply V.finiteOptima_iff_faithful_pullbacks.mpr
  intro B f hf hp
  obtain ⟨R,hR⟩ := h B f hf hp
  exact R.finiteOptima hR _ isClosed_univ

end ZilberPink.Coordinates
