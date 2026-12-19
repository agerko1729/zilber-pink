import ZilberPink.OBSystem
import ZilberPink.ArithmeticAutomorphism

/-!
# Coefficient conjugation on operator diagrams
-/

namespace ZilberPink.OrbitDescent.Spread.System

variable {I V L K : Type} [AddCommGroup V] [Module ℂ V]
    (G : Subalgebra ℂ (Module.End ℂ V)) (Y : (I → ℂ) → System V L K)

structure Conjugation (σ : ArithmeticAut) where
  action : V ≃ V
  allowed : ∀ f : G, ∃ g : G, ∀ v, g.val (action v) = action (f.val v)
  unary : ∀ x i v, (Y (σ ∘ x)).unary i (action v) = action ((Y x).unary i v)
  binary : ∀ x i v w, (Y (σ ∘ x)).binary i (action v) (action w) = action ((Y x).binary i v w)

variable {G Y}

theorem Conjugation.respects {σ : ArithmeticAut} (A : Conjugation G Y σ)
    {x y : I → ℂ} (he : Equivalent G (Y x) (Y y)) :
    Equivalent G (Y (σ ∘ x)) (Y (σ ∘ y)) := by
  obtain ⟨p, h₁, h₂, h₃, h₄⟩ := he
  obtain ⟨f, hf⟩ := A.allowed p.1
  obtain ⟨g, hg⟩ := A.allowed p.2
  refine ⟨(f, g), ?_⟩
  change Compatible _ _ f.val g.val
  refine ⟨fun v => ?_, fun v => ?_, fun i v => ?_, fun i v w => ?_⟩
  · obtain ⟨v, rfl⟩ := A.action.surjective v
    rw [hf, hg, h₁]
  · obtain ⟨v, rfl⟩ := A.action.surjective v
    rw [hg, hf, h₂]
  · obtain ⟨v, rfl⟩ := A.action.surjective v
    rw [A.unary, hf, h₃, hf, A.unary]
  · obtain ⟨v, rfl⟩ := A.action.surjective v
    obtain ⟨w, rfl⟩ := A.action.surjective w
    rw [A.binary, hf, h₄, hf, hf, A.binary]

end ZilberPink.OrbitDescent.Spread.System
