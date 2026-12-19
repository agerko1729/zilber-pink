import ZilberPink.OBPoint
import ZilberPink.OCFamily

/-!
# Specializing isomorphism equations

The unknown change of coordinates can belong to a
countably generated complex vector space. There is
no uniform degree bound on that change of coordinates.
-/

namespace ZilberPink.OrbitDescent.Spread

open Set MvPolynomial

variable {I J V : Type} [AddCommGroup V] [Module ℂ V]

def admissible (F : (I → ℂ) → V → Prop) : Set (I → ℂ) := {x | ∃ v, F x v}

theorem algebraic_of_equations [Finite I] [Countable J] (b : J → V)
    (hg : Submodule.span ℂ (range b) = ⊤) (F : (I → ℂ) → V → Prop)
    (hp : ∀ s : Finset J, Equational (fun x : I ⊕ ↥s → ℂ =>
      F (x ∘ Sum.inl) (combine (fun j : s => b j.val) (x ∘ Sum.inr))))
    (hs : Stable (admissible F)) (hn : (admissible F).Nonempty) :
    ∃ x ∈ admissible F, ∀ i, IsAlgebraic ℚ (x i) := by
  classical
  choose E hE using hp
  let u := fun s : Finset J => (Sum.inl : I → I ⊕ ↥s)
  let d := fun s : Finset J => (1 : MvPolynomial (I ⊕ ↥s) ℂ)
  have he : projected u E d = admissible F := by
    ext x
    constructor
    · rintro ⟨s, y, ⟨hy, _⟩, rfl⟩
      exact ⟨_, (hE s y).mp hy⟩
    rintro ⟨v, hv⟩
    have hm : v ∈ Submodule.span ℂ (range b) := by rw [hg]; trivial
    obtain ⟨s, y, hy⟩ := exists_combine hm
    refine ⟨s, Sum.elim x y, ⟨(hE s _).mpr ?_, ?_⟩, rfl⟩
    · change F x (combine (fun j : s => b j.val) y)
      rwa [hy]
    simp only [d, map_one, ne_eq, one_ne_zero, not_false_eq_true]
  rw [← he] at hs hn ⊢
  exact projected_algebraic u E d hs hn

end ZilberPink.OrbitDescent.Spread
