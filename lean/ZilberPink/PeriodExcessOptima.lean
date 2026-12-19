import ZilberPink.PeriodExcessPiece
import ZilberPink.ZilberPinkConjecture

/-!
# From numerical non-density to finiteness for source defect on every closed input
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r)

/-- It suffices to find one smooth piece of each irreducible closed
input on which the numerical exceptions of the restricted system are
not Zariski dense. -/
theorem finiteOptima_of_nondense_pieces
    (h : ∀ Y : Subvariety A.X, ∃ S : SmoothPiece A Y, closure (locus (V.pullback S.regular).data.numerical) ≠ univ) :
    V.FiniteOptima := by
  letI := A.M.noetherian
  apply NonDenseDrops.finite_optima
  intro Y
  obtain ⟨S,hS⟩ := h Y
  exact S.source_drops_of_nondense V hS

theorem numerical_nondense_of_finiteOptima (h : V.FiniteOptima) :
    closure (locus V.data.numerical) ≠ univ := by
  obtain ⟨z⟩ := (inferInstance : Nonempty A.X)
  have hf := V.numerical_of_finiteOptima A.smooth (le_refl (V.monodromyGroup z)) h
  rw [V.chosenImageNumerical_eq,V.imageNumerical_eq_smooth A.smooth] at hf
  rw [hf.1.2.2.closure_eq]
  exact hf.2

theorem finiteOptima_iff_nondense_pieces : V.FiniteOptima ↔
    ∀ Y : Subvariety A.X, ∃ S : SmoothPiece A Y, closure (locus (V.pullback S.regular).data.numerical) ≠ univ := by
  refine ⟨fun hf Y => ?_,V.finiteOptima_of_nondense_pieces⟩
  obtain ⟨S⟩ := A.exists_smoothPiece Y
  exact ⟨S,(V.pullback S.regular).numerical_nondense_of_finiteOptima (hf.regular_pullback S.regular A.smooth)⟩

end Variation
end
end ZilberPink.Coordinates
