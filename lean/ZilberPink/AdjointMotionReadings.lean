import ZilberPink.AdjointMotionFibers
import Mathlib.Algebra.AlgebraicCard

/-! Finite ambiguity of each algebraically determined scalar in an arithmetic constructible family. -/

namespace ZilberPink.AdjointMotion

open Set Function Matrix Coordinates Module
noncomputable section

open AffineTest

variable {I J : Type} [Finite I] [Finite J] {S : Set (I → ℂ)}
    {f : (I → ℂ) → J → ℂ} {g : (I → ℂ) → ℂ}

theorem uniform_readings (hS : Test S) (hs : ∀ σ : ArithmeticAut, ∀ x ∈ S, σ ∘ x ∈ S)
    (hf : ∀ i, Expression (fun x => f x i)) (hg : Expression g)
    (hf' : ∀ (σ : ArithmeticAut) x, f (σ ∘ x) = σ ∘ f x) (hg' : ∀ (σ : ArithmeticAut) x, g (σ ∘ x) = σ (g x))
    (ha : ∀ x ∈ S, (∀ i, IsAlgebraic ℚ (f x i)) → IsAlgebraic ℚ (g x)) :
    ∃ d : ℕ, ∀ t, (g '' {x ∈ S | f x = t}).Finite ∧ (g '' {x ∈ S | f x = t}).ncard ≤ d := by
  let U : Set (J ⊕ Unit → ℂ) := {t | ∃ x ∈ S, f x = t ∘ Sum.inl ∧ g x = t (.inr ())}
  have ht : Test U := by
    apply Test.for_some
    let p := fun (t : (J ⊕ Unit) ⊕ I → ℂ) => t ∘ Sum.inr
    have hp (i) : Expression (fun t => p t i) := Expression.proj _
    have he (u : (I → ℂ) → ℂ) (h : Expression u) : Expression (fun t => u (p t)) := by
      obtain ⟨q,hq⟩ := h
      simp_rw [hq]
      exact Expression.polynomial hp q
    have h₁ : Test {t | f (p t) = (fun i => t (.inl (.inl i)))} :=
      Test.tuple_eq (fun i => he _ (hf i)) (fun _ => Expression.proj _)
    have h₂ : Test {t | g (p t) = t (.inl (.inr ()))} := Test.eq (he _ hg) (Expression.proj _)
    exact (hS.preimage hp).inter (h₁.inter h₂)
  have hu (σ : ArithmeticAut) (t) (h : t ∈ U) : σ ∘ t ∈ U := by
    obtain ⟨x,hx,hf,hg⟩ := h
    refine ⟨σ ∘ x,hs _ _ hx,?_,?_⟩
    · rw [hf',hf]
      rfl
    · rw [hg',hg]
      rfl
  have he (t) : lineFiber U t = g '' {x ∈ S | f x = t} := by
    ext z
    exact ⟨fun ⟨x,hx,hf,hg⟩ => ⟨x,⟨hx,hf⟩,hg⟩,fun ⟨x,⟨hx,hf⟩,hg⟩ => ⟨x,hx,hf,hg⟩⟩
  have hc (t) (ht : ∀ i, IsAlgebraic ℚ (t i)) : (lineFiber U t).Countable := by
    rw [he]
    refine (Algebraic.countable ℚ ℂ).mono ?_
    rintro z ⟨x,⟨hx,rfl⟩,rfl⟩
    exact ha x hx ht
  simpa only [he] using ht.uniform_line_fibers hu hc

end
end ZilberPink.AdjointMotion
