import ZilberPink.ODNoether
import Mathlib.Data.Complex.Basic

/-!
# An irreducible subset with infinite image

Maximize the vanishing ideal among subsets with infinite
image. A decomposition by two zero sets would put an
infinite image on at least one of them.
-/

namespace ZilberPink.OrbitDescent

open MvPolynomial Set

variable {I A : Type} [Finite I] {S : Set (I → ℂ)} (f : (I → ℂ) → A)

theorem exists_prime_of_infinite (h : (f '' S).Infinite) :
    ∃ T ⊆ S, (f '' T).Infinite ∧ (vanishingIdeal ℂ T).IsPrime := by
  let U := {J : Ideal (MvPolynomial I ℂ) | ∃ T ⊆ S, (f '' T).Infinite ∧ vanishingIdeal ℂ T = J}
  haveI : WellFoundedGT (Ideal (MvPolynomial I ℂ)) := IsNoetherian.wellFoundedGT inferInstance
  obtain ⟨_, ⟨T, ht, hi, rfl⟩, hm⟩ := wellFounded_gt.has_min U ⟨_, S, Subset.rfl, h, rfl⟩
  let E := fun p : MvPolynomial I ℂ => {x ∈ T | eval x p = 0}
  have hev (p : MvPolynomial I ℂ) (hp : (f '' E p).Infinite) : p ∈ vanishingIdeal ℂ T := by
    have hle : vanishingIdeal ℂ T ≤ vanishingIdeal ℂ (E p) := fun _ hq x hx => hq x hx.1
    have he := hle.eq_or_lt.resolve_right (hm _ ⟨E p, fun _ hx => ht hx.1, hp, rfl⟩)
    rw [he]
    exact fun _ hx => hx.2
  refine ⟨T, ht, hi, ?_, ?_⟩
  · intro he
    obtain ⟨_, x, hx, _⟩ := hi.nonempty
    have hu : 1 ∈ vanishingIdeal ℂ T := by rw [he]; trivial
    have hz : eval x 1 = 0 := hu x hx
    simp at hz
  intro p q hpq
  by_cases hp : (f '' E p).Finite
  · refine Or.inr (hev q (fun hq => hi ((hp.union hq).subset ?_)))
    rintro _ ⟨x, hx, rfl⟩
    have hz : eval x (p * q) = 0 := hpq x hx
    rw [map_mul, mul_eq_zero] at hz
    exact hz.imp (fun he => ⟨x, ⟨hx, he⟩, rfl⟩) fun he => ⟨x, ⟨hx, he⟩, rfl⟩
  exact Or.inl (hev p hp)

end ZilberPink.OrbitDescent
