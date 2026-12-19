import Mathlib.RingTheory.Nullstellensatz

/-!
# Satisfying all the tests in one marking

Only the number of variables has to be finite.
An auxiliary constraint on the marking is retained.
-/

namespace ZilberPink.OrbitDescent

open MvPolynomial Set

variable {I J K : Type} [Finite I] [Field K]

theorem simultaneous (T : J → Set (MvPolynomial I K)) (P : (I → K) → Prop)
    (h : ∀ s : Finset J, ∃ x, P x ∧ ∀ j ∈ s, ∀ p ∈ T j, eval x p = 0) :
    ∃ x, P x ∧ ∀ j, ∀ p ∈ T j, eval x p = 0 := by
  classical
  let F (s : Finset J) := Ideal.span {p | ∃ j ∈ s, p ∈ T j}
  haveI : WellFoundedGT (Ideal (MvPolynomial I K)) := IsNoetherian.wellFoundedGT inferInstance
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := wellFounded_gt.has_min (range F) ⟨F ∅, ∅, rfl⟩
  obtain ⟨x, hx, he⟩ := h s
  have ht : F s ≤ RingHom.ker (eval x) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, hj, hp⟩
    exact he j hj _ hp
  refine ⟨x, hx, fun j p hp => ht ?_⟩
  have hm : F s ≤ F (insert j s) := by
    apply Ideal.span_mono
    rintro _ ⟨k, hk, hq⟩
    exact ⟨k, Finset.mem_insert_of_mem hk, hq⟩
  have hh : F s = F (insert j s) :=
    hm.eq_or_lt.resolve_right (hs _ (mem_range_self _))
  rw [hh]
  exact Ideal.subset_span ⟨j, Finset.mem_insert_self .., hp⟩

end ZilberPink.OrbitDescent
