import ZilberPink.UFInduction

/-!
# A uniform bound for components of affine fibers

View the final coordinates as parameters. Induct on the number
of free coordinates, then project the fiber to those coordinates.
-/

namespace ZilberPink.PrimeChart

open Coordinates MvPolynomial Set

variable {n m k : ℕ}

private theorem affineZeroSet_singleton (v : Vec n) : AffineZeroSet {v} := by
  intro w hw
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ v i := by
    by_contra! h
    exact hw (funext h)
  exact ⟨X i - C (v i), by simpa using sub_ne_zero.mpr hi, by simp⟩

/-- Position of a parameter after the free coordinates. -/
def paramIndex (m : ℕ) (i : Fin k) : Fin (k + m) := ⟨i.val + m, Nat.add_lt_add_right i.isLt _⟩

/-- Position of a free coordinate before the parameters. -/
def freeIndex (k : ℕ) (i : Fin m) : Fin (k + m) := ⟨i.val, by omega⟩

theorem exists_joint_params (u : Vec k) (v : Vec m) :
    ∃ w : Vec (k + m), w ∘ paramIndex m = u ∧ w ∘ freeIndex k = v := by
  let w : Vec (k + m) := fun j =>
    if h : j.val < m then v ⟨j.val, h⟩ else u ⟨j.val - m, by omega⟩
  refine ⟨w, ?_, ?_⟩
  · funext i
    simp [w, paramIndex]
  · funext i
    simp [w, freeIndex, i.isLt]

theorem affineZeroSet_params (u : Vec k) : AffineZeroSet {w : Vec (k + m) | w ∘ paramIndex m = u} :=
  (affineZeroSet_singleton u).preimage
    { toFun := fun w => w ∘ paramIndex m, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem uniform_fiber_components (S : Set (Vec (k + m))) (hS : AffineZeroSet S) :
    ∃ N : ℕ, ∀ u : Vec k, (components (S ∩ {w | w ∘ paramIndex m = u})).ncard ≤ N := by
  induction m with
  | zero =>
    refine ⟨1, fun u => ?_⟩
    have h : (components (S ∩ {w | w ∘ paramIndex 0 = u})).Subsingleton := by
      intro P hP Q hQ
      have he (R : Spec k) (hR : R ∈ components (S ∩ {w | w ∘ paramIndex 0 = u})) :
          locus R = {u} := by
        have ht := ((mem_components_iff (hS.inter (affineZeroSet_params u))).mp hR).1
        have hsub : locus R ⊆ {u} := fun _ h => (ht h).2
        obtain ⟨x, hx⟩ := locus_nonempty R
        exact Subset.antisymm hsub (singleton_subset_iff.mpr ((mem_singleton_iff.mp (hsub hx)) ▸ hx))
      apply PrimeSpectrum.ext
      rw [← vanishingIdeal_locus P, ← vanishingIdeal_locus Q, he P hP, he Q hQ]
    exact (ncard_le_one (finite_components _)).mpr h
  | succ m ih =>
    exact uniformBound_tail (A := fun u : Vec k => {w | w ∘ paramIndex m = u})
      (fun u => affineZeroSet_params u) (fun _ ht => ih _ ht) hS

/-- Projection to any tuple of coordinates cannot increase the
number of components of the affine Zariski closure. -/
theorem ncard_components_project (S : Set (Vec n)) (t : Fin m → Fin n) :
    (components ((fun v => v ∘ t) '' S)).ncard ≤ (components S).ncard := by
  classical
  let F := PrimeSpectrum.comap (rename (R := ℂ) t).toRingHom
  let T := (fun v => v ∘ t) '' S
  have hsub : components T ⊆ F '' components S := by
    intro Q hQ
    have hex : ∃ P ∈ components S, F P ≤ Q := by
      by_contra! hn
      letI : Fintype (components S) := (finite_components S).fintype
      have h (P : components S) : ∃ p ∈ (F P.val).asIdeal, p ∉ Q.asIdeal :=
        not_subset.mp (hn _ P.property)
      choose p hp hne using h
      have hy : ∏ P, p P ∈ vanishingIdeal ℂ T := by
        rintro _ ⟨v, hv, rfl⟩
        obtain ⟨P, hP, hv'⟩ := exists_component_of_mem hv
        let i : components S := ⟨P, hP⟩
        have hz : eval (v ∘ t) (p i) = 0 := by rw [← eval_rename]; exact hv' _ (hp i)
        change eval (v ∘ t) (∏ P, p P) = 0
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) hz
      obtain ⟨P, _, hP⟩ := Q.isPrime.prod_mem_iff.mp (hQ.1.2 hy)
      exact hne P hP
    obtain ⟨P, hP, hle⟩ := hex
    have hT : vanishingIdeal ℂ T ≤ (F P).asIdeal := by
      intro p hp
      apply hP.1.2
      intro v hv
      change eval v (rename t p) = 0
      rw [eval_rename]
      exact hp _ ⟨v, hv, rfl⟩
    exact ⟨P, hP, le_antisymm hle (hQ.2 ⟨(F P).isPrime, hT⟩ hle)⟩
  exact (ncard_le_ncard hsub ((finite_components S).image F)).trans (ncard_image_le (finite_components S))

/-- It suffices that the total family is cut out by polynomial
equations in parameters and fiber coordinates together. -/
theorem uniform_components_of_family (F : Vec k → Set (Vec m))
    (h : AffineZeroSet {w | w ∘ freeIndex k ∈ F (w ∘ paramIndex m)}) :
    ∃ N : ℕ, ∀ u, (components (F u)).ncard ≤ N := by
  let S := {w | w ∘ freeIndex k ∈ F (w ∘ paramIndex m)}
  obtain ⟨N, hN⟩ := uniform_fiber_components S h
  refine ⟨N, fun u => ?_⟩
  have he : F u = (fun w => w ∘ freeIndex k) '' (S ∩ {w | w ∘ paramIndex m = u}) := by
    apply Subset.antisymm
    · intro v hv
      obtain ⟨w, hw, he⟩ := exists_joint_params u v
      exact ⟨w, ⟨by simpa only [S, mem_setOf_eq, hw, he] using hv, hw⟩, he⟩
    · rintro _ ⟨w, ⟨hw, rfl⟩, rfl⟩
      exact hw
  rw [he]
  exact (ncard_components_project _ _).trans (hN u)

end ZilberPink.PrimeChart
