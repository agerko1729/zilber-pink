import ZilberPink.OUHorizontal

/-!
# Connection forms along the lifts

Contract the coefficient matrices of the connection form
with the velocities of the two coordinate curves. The
resulting transport equations satisfy the conjugacy
hypothesis used for horizontal jets.
-/

namespace ZilberPink.OrbitDescent.Jet

open Filter
open scoped Topology

variable {I J : Type*} {x y : ℂ → I → ℂ}

theorem RationalPair.sum {σ : ℂ ≃+* ℂ} (s : Finset J) (f g : J → ℂ → ℂ)
    (h : ∀ i ∈ s, RationalPair σ x y (f i) (g i)) :
    RationalPair σ x y (fun z => ∑ i ∈ s, f i z) (fun z => ∑ i ∈ s, g i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RationalPair.const (σ := σ) (x := x) (y := y) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

variable [Fintype I] {r h : ℕ} {σ : ArithmeticAut}

noncomputable def pullConnection (x : ℂ → I → ℂ) (C : I → Frame r r) : Frame r r :=
  fun z a b => ∑ i, C i z a b * deriv (fun t => x t i) z

variable {C D : I → Frame r r} {T U : Frame r r} {A B : Frame r h}

theorem ConjugateODE.connection (H : ConjugateODE σ.toRingEquiv x y)
    (hc : ∀ i, RationalEntries σ x y (C i) (D i)) :
    RationalEntries σ x y (pullConnection x C) (pullConnection y D) :=
  fun a b => RationalPair.sum Finset.univ _ _ fun i _ => (hc i a b).mul (H.equation i)

theorem ConjugateODE.horizontal_pullback (H : ConjugateODE σ.toRingEquiv x y)
    (ht : Transport T (pullConnection x C)) (hu : Transport U (pullConnection y D))
    (hc : ∀ i, RationalEntries σ x y (C i) (D i)) (hf : RationalEntries σ x y A B) :
    ConjugateDerivatives σ (fun z => T z * A z) (fun z => U z * B z) :=
  H.horizontal ht hu (H.connection hc) hf

end ZilberPink.OrbitDescent.Jet
