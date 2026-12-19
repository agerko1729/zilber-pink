import ZilberPink.OPGraph

/-!
# Diagrams of subspaces and arrows

Keep the objects and graphs together as one family. The
same ambient change of basis respects all objects and
arrows, including in an infinite diagram.
-/

namespace ZilberPink.OrbitDescent

noncomputable section

variable {ι J I : Type}

def diagramCopies (ν : J → Type) (s t : I → J) : J ⊕ I → Type
  | .inl j => ν j
  | .inr i => ν (s i) ⊕ ν (t i)

instance {ν : J → Type} [∀ j, Fintype (ν j)] {s t : I → J} (k : J ⊕ I) :
    Fintype (diagramCopies ν s t k) := by
  cases k <;> unfold diagramCopies <;> infer_instance

variable {ν : J → Type} (W : ∀ j, Submodule ℂ ((ν j × ι) → ℂ))
    (s t : I → J) (T : ∀ i, W (s i) →ₗ[ℂ] W (t i))

def diagramSpaces : (k : J ⊕ I) → Submodule ℂ ((diagramCopies ν s t k × ι) → ℂ)
  | .inl j => W j
  | .inr i => (graphMap ((W (t i)).subtype.comp (T i))).range

variable [Fintype ι]

theorem moves_diagram_iff (σ : ArithmeticAut) (A : Matrix ι ι ℂ) :
    MovesSpaces (diagramSpaces W s t T) σ A ↔
      MovesSpaces W σ A ∧ ∀ (i : I) (x y : W (s i)),
        copyAction (ν (s i)) A x.val = σ ∘ y.val →
        copyAction (ν (t i)) A (T i x).val = σ ∘ (T i y).val := by
  constructor
  · intro h
    refine ⟨fun j => h (.inl j), fun i => ?_⟩
    exact ((moves_graph_iff ((W (t i)).subtype.comp (T i)) σ A).mp (h (.inr i))).2
  · rintro ⟨h,he⟩ (j|i)
    · exact h j
    · exact (moves_graph_iff ((W (t i)).subtype.comp (T i)) σ A).mpr ⟨h (s i), he i⟩

theorem pluckerRatios_diagram_iff [DecidableEq ι] [∀ j, Fintype (ν j)] :
    PluckerRatios (diagramSpaces W s t T) ↔ ∀ σ : ArithmeticAut, ∃ A : Matrix ι ι ℂ,
      A.det ≠ 0 ∧ MovesSpaces W σ A ∧ ∀ (i : I) (x y : W (s i)),
        copyAction (ν (s i)) A x.val = σ ∘ y.val →
        copyAction (ν (t i)) A (T i x).val = σ ∘ (T i y).val := by
  simp only [pluckerRatios_iff_move, moves_diagram_iff]

end

end ZilberPink.OrbitDescent
