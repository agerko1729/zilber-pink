import ZilberPink.ACRCountable
import ZilberPink.ACRFinite

/-!
# Specialization from realizations of the conjugate diagrams

The family of variations is on one fixed smooth base. The
realization hypothesis must include all arithmetic conjugates
and the passage from filtered Lie isomorphisms to the allowed
operator isomorphisms. No bound on the ranks or on the
supports of those isomorphisms is used.
-/

namespace ZilberPink.OrbitDescent.Spread.System

open Set Coordinates

variable {I J V L K : Type} [Finite I] [Countable J] [AddCommGroup V] [Module ℂ V]
    (G : Subalgebra ℂ (Module.End ℂ V)) (Y : (I → ℂ) → System V L K)
    {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    {M : ProjectiveModel X n} {hs : M.Smooth} {z : X}
    {r : ArithmeticAut → ℕ} {U : ∀ σ, Variation M (r σ)}

theorem model_of_moving_comparisons (hy : PolynomialSystem Y) (A : ∀ σ, Conjugation G Y σ)
    (b : J → G × G) (hb : Submodule.span ℂ (range b) = ⊤) (x : I → ℂ)
    (D : ∀ σ, (U σ).MonodromySplit hs z)
    (h : ∀ (σ τ : ArithmeticAut) F, (D σ).LieComparison (D τ) F →
      (D σ).moving.variation.RationalFiltered (D τ).moving.variation F →
        Equivalent G (Y (σ ∘ x)) (Y (τ ∘ x))) :
    ∃ y, Equivalent G (Y x) (Y y) ∧ ∀ i, IsAlgebraic ℚ (y i) := by
  classical
  apply (countable_classes_iff_model G Y hy A b hb x).mp
  let c := fun σ => (D σ).movingCharacter
  letI : Countable (range c) := (Variation.MonodromySplit.countable_movingCharacters D).to_subtype
  choose a ha using fun χ : range c => χ.property
  let S := fun σ : ArithmeticAut => {y | Equivalent G (Y (σ ∘ x)) (Y y)}
  refine (countable_range (S ∘ a)).mono ?_
  rintro _ ⟨σ,rfl⟩
  let χ : range c := ⟨c σ,σ,rfl⟩
  obtain ⟨F,⟨hf,hr⟩,_⟩ := (D (a χ)).comparison_of_movingCharacter (D σ) (ha χ)
  have he := h _ _ _ hf hr
  have eqv := equivalent_equivalence (L := L) (K := K) G
  exact ⟨χ,Set.ext fun _ => ⟨fun k => eqv.trans (eqv.symm he) k,fun k => eqv.trans he k⟩⟩

end ZilberPink.OrbitDescent.Spread.System
