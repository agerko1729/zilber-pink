import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Algebraic.Basic

/-!
# The rank jump in the scalar test (§5.2)

For each flag step and rank threshold take the finite list of minors
of that size in the matrix of the image map. A threshold counts if
at least one minor survives. The top line is handled separately.
The adelic statement equating the two weights is a hypothesis here.
-/

namespace ZilberPink.Scalar

open Polynomial
open scoped BigOperators

variable {I : Type*} [Fintype I]

/-- Successful rank thresholds, e.g. pairs (step, size of minor).
Empty families of minors impose no contribution. -/
noncomputable def active (P : I → Finset (Polynomial ℂ)) (y : ℂ) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => ∃ p ∈ P i, p.eval y ≠ 0)

theorem mem_active (P : I → Finset (Polynomial ℂ)) (y : ℂ) (i : I) :
    i ∈ active P y ↔ ∃ p ∈ P i, p.eval y ≠ 0 := by
  classical
  simp [active]

/-- Simultaneous maximality at a reflected point. The reflection can
be taken about half a nonnegative integer. -/
theorem exists_regular_reflection (P : I → Finset (Polynomial ℂ)) (z : ℂ) :
    ∃ n : ℕ, (n : ℂ) - z ≠ z ∧ ∀ y, active P y ⊆ active P ((n : ℂ) - z) := by
  classical
  let bad : Finset ℂ := insert z (Finset.univ.biUnion
    (fun i => (P i).biUnion (fun p => p.roots.toFinset)))
  have inj : Function.Injective (fun n : ℕ => (n : ℂ) - z) :=
    fun _ _ h => Nat.cast_injective (sub_left_inj.mp h)
  have existsGood : ∃ n : ℕ, (n : ℂ) - z ∉ bad := by
    by_contra! hall
    apply Set.infinite_range_of_injective inj
    exact bad.finite_toSet.subset (by rintro _ ⟨n, rfl⟩; exact hall n)
  obtain ⟨n, hn⟩ := existsGood
  refine ⟨n, (fun e => hn (e.symm ▸ Finset.mem_insert_self ..)), ?_⟩
  intro y i hi
  obtain ⟨p, hp, hval⟩ := (mem_active P y i).mp hi
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hval
  apply (mem_active P _ i).mpr
  refine ⟨p, hp, fun hroot => hn ?_⟩
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨p, hp, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr hroot)⟩⟩)

/-- On a vector (v, z v) tensored with (1, y), the surjection of
Lemma 5.4 gives (z - y) v. It vanishes at exactly one point. -/
theorem top_vanishes_iff {E : Type*} [AddCommGroup E] [Module ℂ E]
    (z y : ℂ) (v : E) (hv : v ≠ 0) :
    z • v - y • v = 0 ↔ y = z := by
  rw [← sub_smul, smul_eq_zero, sub_eq_zero]
  exact ⟨fun h => (h.resolve_right hv).symm, fun h => Or.inl h.symm⟩

/-- Sum of the rank thresholds, the top line, and the common
bottom term. The common term may be negative. -/
noncomputable def weight (c : ℤ) (P : I → Finset (Polynomial ℂ)) (z y : ℂ) : ℤ :=
  c + (active P y).card + if y = z then 0 else 1

theorem weight_jump (c : ℤ) (P : I → Finset (Polynomial ℂ)) (z : ℂ) :
    ∃ n : ℕ, weight c P z z < weight c P z ((n : ℂ) - z) := by
  obtain ⟨n, hne, hinc⟩ := exists_regular_reflection P z
  refine ⟨n, ?_⟩
  have := Finset.card_le_card (hinc z)
  simp only [weight, if_neg hne, if_true]
  omega

/-- Deduction after the comparison of the two *exact* weights.
Proving this comparison for the generated flags remains open. -/
theorem algebraic_of_weight_comparison (c : ℤ) (P : I → Finset (Polynomial ℂ)) (z : ℂ)
    (compare : ¬ IsAlgebraic ℚ z → ∀ n : ℕ, weight c P z z = weight c P z ((n : ℂ) - z)) :
    IsAlgebraic ℚ z := by
  by_contra h
  obtain ⟨n, hn⟩ := weight_jump c P z
  exact hn.ne (compare h n)

end ZilberPink.Scalar
