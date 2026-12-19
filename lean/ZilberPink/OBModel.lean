import ZilberPink.OBInvariant
import ZilberPink.OBEquations
import ZilberPink.OBConjugate

/-!
# Specialization of an operator diagram

The change of coordinates and its inverse are taken
from a countably generated vector space of allowed maps.
Each ordered pair of these maps has finite support in
a spanning family, but their supports may vary with the
arithmetic automorphism.
-/

namespace ZilberPink.OrbitDescent.Spread.System

variable {I J V L K : Type} [Finite I] [Countable J] [AddCommGroup V] [Module ℂ V]
    (G : Subalgebra ℂ (Module.End ℂ V)) (Y : (I → ℂ) → System V L K)

theorem invariant_iff_model (hy : PolynomialSystem Y) (A : ∀ σ, Conjugation G Y σ)
    (b : J → G × G) (hb : Submodule.span ℂ (Set.range b) = ⊤) (x : I → ℂ) :
    (∀ σ : ArithmeticAut, Equivalent G (Y x) (Y (σ ∘ x))) ↔
      ∃ y, Equivalent G (Y x) (Y y) ∧ ∀ i, IsAlgebraic ℚ (y i) := by
  let R := fun x y => Equivalent G (Y x) (Y y)
  have eqv : Equivalence R :=
    ⟨fun _ => (equivalent_equivalence G).refl _, fun h => (equivalent_equivalence G).symm h,
      fun h k => (equivalent_equivalence G).trans h k⟩
  let F := fun y (p : G × G) => Compatible (Y x) (Y y) p.1.val p.2.val
  refine invariant_class_iff R eqv (fun σ _ _ h => (A σ).respects h) x b hb F (fun _ => Iff.rfl) ?_
  intro s
  exact hy.gauges G (Y x) Sum.inl (combine_family (fun j : s => b j.val) Sum.inr)

end ZilberPink.OrbitDescent.Spread.System
