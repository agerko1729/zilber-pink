import ZilberPink.PeriodSliceTransfer
import ZilberPink.FaithfulPiece

/-!
# An induction reducing finiteness on all closed inputs to maximal source rank
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r)

/-- Test only injective regular maps with full generic source rank.
The test on each such base is Zariski non-density of the numerical union. -/
def NonDenseOnSlices : Prop :=
  ∀ (B : ModelObj) (f : B.X → A.X) (hf : B.M.RegularInCharts A.M f), Injective f →
    (∀ z, Nonempty (FaithfulSpread B z)) →
    (V.pullback hf).data.p (whole B.X) = sdim (whole B.X) →
      closure (locus (V.pullback hf).data.numerical) ≠ univ

private theorem of_slices_on_smaller (d : ℕ) :
    ∀ (A : ModelObj) (r : ℕ) (V : Variation A.M r),
      sdim (whole A.X) = d → V.NonDenseOnSlices → V.FiniteOptima := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro A r V hd h
    have small (B : ModelObj) (hb : sdim (whole B.X) < sdim (whole A.X))
        (f : B.X → A.X) (hf : B.M.RegularInCharts A.M f) (hi : Injective f) : (V.pullback hf).FiniteOptima := by
      rw [hd] at hb
      apply ih (Order.height (whole B.X)).toNat (Int.ofNat_lt.mp hb) B r _ rfl
      exact fun C g hg hi' => h C (f ∘ g) (hf.comp hg) (hi.comp hi')
    apply V.finiteOptima_of_nondense_pieces
    intro Y
    by_cases hy : Y = whole A.X
    · subst Y
      rcases (V.period_le_sdim (whole A.X)).eq_or_lt with he|hl
      · obtain ⟨S,hS⟩ := A.exists_faithful_piece
        refine ⟨S,h S.B S.val S.regular S.embedding.injective hS ?_⟩
        rw [V.pullback_period S.regular A.smooth,S.image_of_whole,S.dimension_of_whole,he]
      obtain ⟨S,hS⟩ := V.exists_finite_piece_of_lower hl small
      exact ⟨S,(V.pullback S.regular).numerical_nondense_of_finiteOptima hS⟩
    obtain ⟨S⟩ := A.exists_smoothPiece Y
    have ht := sdim_strictMono A.smooth.1 (lt_of_le_of_ne (le_whole Y) hy)
    have hs := small S.B (S.dimension_of_whole.trans_lt ht) S.val S.regular S.embedding.injective
    exact ⟨S,(V.pullback S.regular).numerical_nondense_of_finiteOptima hs⟩

theorem finiteOptima_iff_nondense_slices : V.FiniteOptima ↔ V.NonDenseOnSlices :=
  ⟨fun h _ _ hf _ _ _ => (V.pullback hf).numerical_nondense_of_finiteOptima (h.regular_pullback hf A.smooth),
    of_slices_on_smaller (Order.height (whole A.X)).toNat A r V rfl⟩

end Variation
end
end ZilberPink.Coordinates
