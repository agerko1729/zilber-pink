import ZilberPink.OPArrows
import ZilberPink.OPFrame
import ZilberPink.OPLinear

/-!
# Algebraic coordinates for a diagram of subspaces and arrows

One ambient matrix gives algebraic column bases for every
object and makes all arrows preserve algebraic coordinates.
The hypothesis includes the scalar tests on the graphs.
-/

namespace ZilberPink.OrbitDescent

variable {ι J I : Type} [Fintype ι] [DecidableEq ι] {ν : J → Type} [∀ j, Fintype (ν j)]
    (W : ∀ j, Submodule ℂ ((ν j × ι) → ℂ))
    (s t : I → J) (T : ∀ i, W (s i) →ₗ[ℂ] W (t i))

theorem exists_algebraic_diagram (h : PluckerRatios (diagramSpaces W s t T)) :
    ∃ A : Matrix ι ι ℂ, A.det ≠ 0 ∧
      (∀ j, AlgebraicColumns (Module.finrank ℂ (W j)) ((W j).map (copyAction (ν j) A))) ∧
      ∀ (i : I) (x : W (s i)), (∀ k, IsAlgebraic ℚ (copyAction (ν (s i)) A x.val k)) →
        ∀ k, IsAlgebraic ℚ (copyAction (ν (t i)) A (T i x).val k) := by
  obtain ⟨A, hA, he⟩ := (pluckerRatios_iff_algebraic _).mp h
  refine ⟨A, hA, fun j => he (.inl j), fun i x hx k => ?_⟩
  exact algebraic_of_graph ((W (t i)).subtype.comp (T i)) hA (he (.inr i)) x hx k

end ZilberPink.OrbitDescent
