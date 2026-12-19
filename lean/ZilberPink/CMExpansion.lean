import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Integral coefficients of finite asymptotic expansions
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace CM

/-- The complex algebraic integers. -/
abbrev O := integralClosure ℤ ℂ

variable {X : Type} {l : Filter X} {q f g : X → ℂ}

def tail (q f : X → ℂ) (c : ℂ) : X → ℂ := fun x => (f x - c) / q x

/-- Repeatedly take the limit and divide out one power of the parameter. -/
def Jet (l : Filter X) (q : X → ℂ) : ℕ → (X → ℂ) → Prop
  | 0, _ => True
  | n+1, f => ∃ c ∈ O, Tendsto f l (𝓝 c) ∧ Jet l q n (tail q f c)

def Expansion (l : Filter X) (q f : X → ℂ) : Prop := ∀ n, Jet l q n f

namespace Jet

theorem congr' {n : ℕ} (h : Jet l q n f) (he : f =ᶠ[l] g) : Jet l q n g := by
  induction n generalizing f g with
  | zero => trivial
  | succ n ih =>
    obtain ⟨c,hc,ht,hs⟩ := h
    exact ⟨c,hc,ht.congr' he,ih hs (he.mono fun x hx => by simp [tail,hx])⟩

theorem lower {n : ℕ} (h : Jet l q (n+1) f) : Jet l q n f := by
  induction n generalizing f with
  | zero => trivial
  | succ n ih =>
    obtain ⟨c,hc,ht,hs⟩ := h
    exact ⟨c,hc,ht,ih hs⟩

theorem const {c : ℂ} (hc : c ∈ O) (n : ℕ) : Jet l q n (fun _ => c) := by
  induction n generalizing c with
  | zero => trivial
  | succ n ih =>
    exact ⟨c,hc,tendsto_const_nhds,(ih O.zero_mem).congr' (.of_forall fun x => by simp [tail])⟩

theorem add {n : ℕ} (h : Jet l q n f) (k : Jet l q n g) : Jet l q n (fun x => f x + g x) := by
  induction n generalizing f g with
  | zero => trivial
  | succ n ih =>
    obtain ⟨a,ha,hu,hs⟩ := h
    obtain ⟨b,hb,hv,ht⟩ := k
    exact ⟨a+b,O.add_mem ha hb,hu.add hv,(ih hs ht).congr' (.of_forall fun x => by unfold tail; ring)⟩

theorem mul {n : ℕ} (h : Jet l q n f) (k : Jet l q n g) : Jet l q n (fun x => f x * g x) := by
  induction n generalizing f g with
  | zero => trivial
  | succ n ih =>
    have hg := k.lower
    obtain ⟨a,ha,hu,hs⟩ := h
    obtain ⟨b,hb,hv,ht⟩ := k
    refine ⟨a*b,O.mul_mem ha hb,hu.mul hv,?_⟩
    exact ((ih hs hg).add (ih (const ha n) ht)).congr' (.of_forall fun x => by unfold tail; ring)

end Jet

end CM
end
end ZilberPink.Legendre
