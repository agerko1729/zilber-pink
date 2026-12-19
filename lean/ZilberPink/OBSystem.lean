import ZilberPink.OBPoint
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Isomorphisms of operator diagrams

The allowed maps and their inverses lie in a prescribed
algebra of operators. The operators to be intertwined,
for example covariant derivatives on sections, need only
be complex linear. The binary operations can include a
Lie bracket.
-/

namespace ZilberPink.OrbitDescent.Spread

variable {V L K : Type} [AddCommGroup V] [Module ℂ V]

structure System (V L K : Type) [AddCommGroup V] [Module ℂ V] where
  unary : L → V →ₗ[ℂ] V
  binary : K → V →ₗ[ℂ] V →ₗ[ℂ] V

namespace System

variable (G : Subalgebra ℂ (Module.End ℂ V)) (X Y Z : System V L K)

def Compatible (f g : V →ₗ[ℂ] V) : Prop :=
  (∀ v, g (f v) = v) ∧ (∀ v, f (g v) = v) ∧
  (∀ i v, f (X.unary i v) = Y.unary i (f v)) ∧
  (∀ i v w, f (X.binary i v w) = Y.binary i (f v) (f w))

def Equivalent : Prop := ∃ p : G × G, Compatible X Y p.1.val p.2.val

theorem equivalent_equivalence : Equivalence (Equivalent (L := L) (K := K) G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X
    exact ⟨(1, 1), fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  · rintro X Y ⟨⟨f, g⟩, h₁, h₂, h₃, h₄⟩
    refine ⟨(g, f), h₂, h₁, fun i v => ?_, fun i v w => ?_⟩
    · simpa only [h₂, h₁] using congrArg g.val (h₃ i (g.val v)).symm
    · simpa only [h₂, h₁] using congrArg g.val (h₄ i (g.val v) (g.val w)).symm
  · rintro X Y Z ⟨⟨f, g⟩, h₁, h₂, h₃, h₄⟩ ⟨⟨a, b⟩, k₁, k₂, k₃, k₄⟩
    refine ⟨(a * f, g * b), ?_, ?_, ?_, ?_⟩
    · exact fun v => (congrArg g.val (k₁ (f.val v))).trans (h₁ v)
    · exact fun v => (congrArg a.val (h₂ (b.val v))).trans (k₂ v)
    · exact fun i v => (congrArg a.val (h₃ i v)).trans (k₃ i (f.val v))
    · exact fun i v w => (congrArg a.val (h₄ i v w)).trans (k₄ i (f.val v) (f.val w))

end System
end ZilberPink.OrbitDescent.Spread
