import ZilberPink.OCFiber
import ZilberPink.OCBasis

/-!
# An algebraic point in a stable countable union of images

Each set is a projection of polynomial equations with a
principal open constraint. Only their union must be invariant
under the automorphisms fixing the algebraic numbers.
-/

namespace ZilberPink.OrbitDescent

open Set MvPolynomial

variable {I J : Type} {B : J → Type}
    (u : ∀ j, I → B j) (E : ∀ j, Set (MvPolynomial (B j) ℂ)) (d : ∀ j, MvPolynomial (B j) ℂ)

def projected : Set (I → ℂ) := {y | ∃ j x, x ∈ patches (E j) (d j) ∧ x ∘ u j = y}

def Stable (S : Set (I → ℂ)) : Prop := ∀ (σ : ArithmeticAut) x, x ∈ S → σ ∘ x ∈ S

variable [Countable J] [∀ j, Finite (B j)]

theorem projected_coordinate (h : Stable (projected u E d)) (hn : (projected u E d).Nonempty) (i : I) :
    ∃ x ∈ projected u E d, IsAlgebraic ℚ (x i) := by
  by_cases hf : ∀ j, ((fun x => x (u j i)) '' patches (E j) (d j)).Finite
  · obtain ⟨x, hx⟩ := hn
    refine ⟨x, hx, algebraic_of_countable_orbit ?_⟩
    refine (Set.countable_iUnion (fun j => (hf j).countable)).mono ?_
    rintro _ ⟨σ, rfl⟩
    obtain ⟨j, a, ha, he⟩ := h σ x hx
    exact mem_iUnion.mpr ⟨j, a, ha, congrFun he i⟩
  obtain ⟨j, hj⟩ := not_forall.mp hf
  obtain ⟨x, hx, hi⟩ := exists_algebraic_coordinate _ hj
  exact ⟨x ∘ u j, ⟨j, x, hx, rfl⟩, hi⟩

theorem projected_algebraic [Finite I] (h : Stable (projected u E d)) (hn : (projected u E d).Nonempty) :
    ∃ x ∈ projected u E d, ∀ i, IsAlgebraic ℚ (x i) := by
  classical
  letI := Fintype.ofFinite I
  have H (s : Finset I) : ∃ x ∈ projected u E d, ∀ i ∈ s, IsAlgebraic ℚ (x i) := by
    induction s using Finset.induction_on generalizing E with
    | empty => obtain ⟨x, hx⟩ := hn; exact ⟨x, hx, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨x, hx, ha⟩ := projected_coordinate u E d h hn i
      let F := fun j => insert (X (u j i) - C (x i)) (E j)
      have he (y) : y ∈ projected u F d ↔ y ∈ projected u E d ∧ y i = x i := by
        constructor
        · rintro ⟨j, a, ⟨hv, hd⟩, rfl⟩
          have hh := hv _ (mem_insert _ _)
          rw [map_sub, eval_X, eval_C, sub_eq_zero] at hh
          exact ⟨⟨j, a, ⟨fun p hp => hv p (mem_insert_of_mem _ hp), hd⟩, rfl⟩, hh⟩
        rintro ⟨⟨j, a, ⟨hv, hd⟩, rfl⟩, hh⟩
        refine ⟨j, a, ⟨?_, hd⟩, rfl⟩
        rintro p (rfl | hp)
        · rw [map_sub, eval_X, eval_C, sub_eq_zero]; exact hh
        exact hv p hp
      have hh : Stable (projected u F d) := by
        intro σ y hy
        obtain ⟨hy, hc⟩ := (he y).mp hy
        exact (he _).mpr ⟨h σ y hy, by rw [Function.comp_apply, hc, σ.fix ha]⟩
      obtain ⟨y, hy, hs⟩ := ih F hh ⟨x, (he _).mpr ⟨hx, rfl⟩⟩
      obtain ⟨hy, he⟩ := (he y).mp hy
      exact ⟨y, hy, fun k hk => (Finset.mem_insert.mp hk).elim (fun h => by rwa [h, he]) (hs k)⟩
  obtain ⟨x, hx, he⟩ := H Finset.univ
  exact ⟨x, hx, fun i => he i (Finset.mem_univ i)⟩

end ZilberPink.OrbitDescent
