import ZilberPink.OrbitTestList
import ZilberPink.LineJetShort

/-! Uniform finite scalar tests for moving Lie systems on an algebraic punctured line. -/

namespace ZilberPink.Fuchsian.FilteredLine

open Coordinates
noncomputable section

namespace LineJet

variable {P : Finset ℂ} {r : ℕ} {x : ℂ}

def FiniteRatios (a : Fin r → ℤ) (A : Data r) (x : ℂ) (l N : ℕ) : Prop :=
  ∃ (F : Flow A x) (Q : Mat r), Q.det ≠ 0 ∧ OrbitDescent.ListRatios (shortList r l) (F.configuration a Q) N

theorem uniform_powers (a : Fin r → ℤ) (l : ℕ) :
    ∃ N, ∀ A x, ShortJointRatios a A x l ↔ FiniteRatios a A x l N := by
  obtain ⟨N,hN⟩ := OrbitDescent.exists_list_bound (Fin r) (fun t => Fin (arity a t))
    (copyIndex a) (shortList r l)
  refine ⟨N,fun A x => ?_⟩
  constructor
  · rintro ⟨F,Q,hQ,h⟩
    exact ⟨F,Q,hQ,(hN _).mpr (Flow.shortRatios_iff.mp h)⟩
  rintro ⟨F,Q,hQ,h⟩
  exact ⟨F,Q,hQ,Flow.shortRatios_iff.mpr ((hN _).mp h)⟩

theorem uniform_finite_iff (a : Fin r → ℤ) (hp : ∀ p ∈ P, IsAlgebraic ℚ p)
    (hx : x ∉ P) (hq : IsAlgebraic ℚ x) (e : Option (Fin r) → ℕ) (n : ℕ) :
    ∃ l N : ℕ, 0 < l ∧ ∀ A, Fits P e n A → (JointRatios a A x ↔ FiniteRatios a A x l N) := by
  obtain ⟨l,hl,ht⟩ := uniform_short_iff a hp hx hq e n
  obtain ⟨N,hN⟩ := uniform_powers a l
  exact ⟨l,N,hl,fun A h => (ht A h).trans (hN A x)⟩

end LineJet

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {z : Space P} {x : ℂ}

theorem arithmetic_iff_finiteRatios (D : V.MonodromySplit (smooth P) z) (b : Fin D.s → ℤ)
    (hp : ∀ p ∈ P, IsAlgebraic ℚ p) (hx : x ∉ P) (hq : IsAlgebraic ℚ x) :
    ∃ l N : ℕ, 0 < l ∧ ∀ U, Presents D b U → BoundedFrame P U → RigidAt b U x →
      ((∃ W, Presents D b W ∧ Defined P W) ↔ LineJet.FiniteRatios b U x l N) := by
  obtain ⟨l,hl,ht⟩ := arithmetic_iff_shortRatios D b hp hx hq
  obtain ⟨N,hN⟩ := LineJet.uniform_powers b l
  exact ⟨l,N,hl,fun U h hb hr => (ht U h hb hr).trans (hN U x)⟩

end
end ZilberPink.Fuchsian.FilteredLine
