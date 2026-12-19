import ZilberPink.ODCriterion
import ZilberPink.OWNecessary

/-!
# Exactness of the alternating scalar tests

For a possibly infinite family of nonzero tensor lines, the
tests on finite subfamilies and all their powers are equivalent
to simultaneous projective equivalence with every arithmetic
conjugate.
-/

namespace ZilberPink.OrbitDescent

variable {ι α β J : Type} [Fintype ι] {μ ν : J → Type}
    [∀ j, Fintype (μ j)] [∀ j, DecidableEq (μ j)]

theorem lineMoves_joined [Fintype J] [DecidableEq J] (U W : ∀ j, Copies ι (μ j) (ν j))
    {A : Matrix ι ι ℂ} (h : ∀ j, LineMoves (U j) (W j) A) :
    LineMoves (joined U) (joined W) A := by
  choose b hb he using h
  refine ⟨∏ j, b j, Finset.prod_ne_zero_iff.mpr (fun j _ => hb j), ?_⟩
  rw [← joined_act]
  simp only [he]
  ext c i
  simp [joined, Finset.prod_mul_distrib]

variable [DecidableEq ι]

theorem algebraicRatios_repeated_iff_move [Fintype α] [DecidableEq α] [Fintype β] (x : Copies ι α β) :
    (∀ m, AlgebraicRatios (repeated m x)) ↔
      ∀ σ : ArithmeticAut, ∃ A : Matrix ι ι ℂ, A.det ≠ 0 ∧ LineMoves x (conjugate σ x) A := by
  refine ⟨exists_conjugate_move x, fun h => algebraicRatios_repeated_of_move ?_⟩
  intro σ
  obtain ⟨A, _, hA⟩ := h σ
  exact ⟨A, hA⟩

theorem configurationRatios_iff_move [∀ j, Fintype (ν j)]
    (U : ∀ j, Copies ι (μ j) (ν j)) (hu : ∀ j, U j ≠ 0) :
    ConfigurationRatios U ↔ ∀ σ : ArithmeticAut, ∃ A : Matrix ι ι ℂ,
      A.det ≠ 0 ∧ ∀ j, LineMoves (U j) (conjugate σ (U j)) A := by
  classical
  refine ⟨exists_simultaneous_move U hu, ?_⟩
  intro h s
  let X := fun j : s => U j.val
  apply (algebraicRatios_repeated_iff_move (joined X)).mpr
  intro σ
  obtain ⟨A, hA, he⟩ := h σ
  refine ⟨A, hA, ?_⟩
  have hm : joined (fun j => conjugate σ (X j)) = conjugate σ (joined X) :=
    joined_map X σ.toRingEquiv
  rw [← hm]
  exact lineMoves_joined X _ fun j => he j.val

end ZilberPink.OrbitDescent
