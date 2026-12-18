import ZilberPink.AffineLine
import ZilberPink.ArithmeticDensity
import ZilberPink.Curve

/-!
# Arithmetic models of the punctured affine line

When the deleted points have algebraic coordinates, the model is
stable. Some point has the entire line as its arithmetic envelope.
-/

namespace ZilberPink.Coordinates

open Set

theorem ProjectiveModel.definedOverAlgebraics_univ {X : Type} [TopologicalSpace X]
    {n : ℕ} (M : ProjectiveModel X n) : Chow.DefinedOverAlgebraics M.chow univ := by
  refine ⟨∅, by simp, ?_⟩
  ext x
  simp only [mem_univ, mem_setOf_eq, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
  rfl

namespace AffineLine

variable {F : Finset ℂ}

theorem stable_of_algebraic (hF : ∀ t ∈ F, IsAlgebraic ℚ t) :
    (model F).StableOverAlgebraics := by
  intro σ x
  have hn : σ (coord x) ∉ F := by
    intro h
    have he := σ.injective (σ.fix (hF _ h))
    exact coord_notMem x (he ▸ h)
  refine ⟨of (σ (coord x)) hn, 1, one_ne_zero, ?_⟩
  rw [one_smul]
  funext i
  fin_cases i <;> simp [model]

theorem stable : (model ∅).StableOverAlgebraics := stable_of_algebraic (by simp)

theorem exists_nonarithmetic_point (h : (model F).StableOverAlgebraics) :
    ∃ x : Space F, ¬ Chow.DefinedOverAlgebraics (model F).chow {x} ∧
      h.envelope (point x) = whole (Space F) := by
  haveI : Infinite ↥((F : Set ℂ)ᶜ) := infinite_coe_iff.mpr F.finite_toSet.infinite_compl
  obtain ⟨x, _, hx⟩ := h.exists_arithmeticClosure_eq_envelope (analyticCover F (whole (Space F)))
  have hu := le_antisymm (le_whole (h.envelope (whole (Space F)))) (h.le_envelope (whole (Space F)))
  rw [hu] at hx
  refine ⟨x, ?_, TopologicalSpace.IrreducibleCloseds.ext hx⟩
  intro hd
  have he := (model F).arithmeticClosure_minimal hd (Subset.rfl : {x} ⊆ {x})
  rw [hx] at he
  exact infinite_univ ((finite_singleton x).subset he)

end AffineLine
end ZilberPink.Coordinates
