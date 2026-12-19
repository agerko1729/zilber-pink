import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.MvPolynomial.Basic
import ZilberPink.UFFamilies

/-!
# Uniform component bounds for polynomial systems

All subspaces of a finite-dimensional polynomial space are
images of linear endomorphisms of that space. Their matrices
give a single polynomial family covering the zero loci of
arbitrary systems from the space.
-/

namespace ZilberPink.PrimeChart

open Coordinates MvPolynomial Set Module

variable {n : ℕ}

theorem uniform_components_of_submodule (R : Submodule ℂ (Pol n)) [FiniteDimensional ℂ R] :
    ∃ N : ℕ, ∀ F : Set (Pol n), F ⊆ R →
      (components {x | ∀ p ∈ F, eval x p = 0}).ncard ≤ N := by
  classical
  let d := finrank ℂ R
  let b := finBasis ℂ R
  let k := Fintype.card (Fin d × Fin d)
  let e := Fintype.equivFin (Fin d × Fin d)
  let S := fun a : Vec k => {x : Vec n | ∀ i : Fin d, ∑ j, a (e (i, j)) * eval x (b j).val = 0}
  have hS : AffineZeroSet {w | w ∘ freeIndex k ∈ S (w ∘ paramIndex n)} := by
    intro w hw
    let p : Fin d → Pol (k + n) := fun i =>
      ∑ j, X (paramIndex n (e (i, j))) * rename (freeIndex k) (b j).val
    have hp (u : Vec (k + n)) : u ∘ freeIndex k ∈ S (u ∘ paramIndex n) ↔ ∀ i, eval u (p i) = 0 := by
      simp only [S, mem_setOf_eq, Function.comp_apply, p, map_sum, map_mul, eval_X, eval_rename]
    obtain ⟨i, hi⟩ := not_forall.mp ((hp w).not.mp hw)
    exact ⟨p i, hi, fun y hy => (hp y).mp hy i⟩
  obtain ⟨N, hN⟩ := uniform_components_of_family S hS
  refine ⟨N, fun F hF => ?_⟩
  let W := Submodule.span ℂ ((Subtype.val : R → Pol n) ⁻¹' F)
  obtain ⟨T, hT⟩ := W.exists_isCompl
  let L := W.projection T hT
  let a : Vec k := fun l => b.repr (L (b (e.symm l).1)) (e.symm l).2
  let ev (x : Vec n) : R →ₗ[ℂ] ℂ := (aeval x).toLinearMap.comp R.subtype
  have hv (x : Vec n) (i : Fin d) : ∑ j, a (e (i, j)) * eval x (b j).val = ev x (L (b i)) := by
    have he := congrArg (ev x) (b.sum_repr (L (b i)))
    simp only [map_sum, map_smul, smul_eq_mul] at he
    simp only [a, Equiv.symm_apply_apply]
    exact he
  have he : {x | ∀ p ∈ F, eval x p = 0} = S a := by
    ext x
    simp only [S, mem_setOf_eq, hv]
    constructor
    · intro h
      have hl : W ≤ (ev x).ker := Submodule.span_le.mpr (fun p hp => h p.val hp)
      exact fun i => hl (Submodule.projection_apply_mem hT (b i))
    intro h p hp
    have hz : (ev x).comp L = 0 := b.ext fun i => h i
    let v : R := ⟨p, hF hp⟩
    have hm : v ∈ W := Submodule.subset_span hp
    have he : L v = v := Submodule.projection_apply_left hT ⟨v, hm⟩
    have h' := DFunLike.congr_fun hz v
    change ev x (L v) = 0 at h'
    rwa [he] at h'
  rw [he]
  exact hN a

/-- The bound depends only on the number of variables and total
degree. The number of equations and their coefficients may vary. -/
theorem uniform_components (n b : ℕ) :
    ∃ N : ℕ, ∀ F : Set (Pol n), (∀ p ∈ F, p.totalDegree ≤ b) →
      (components {x | ∀ p ∈ F, eval x p = 0}).ncard ≤ N := by
  obtain ⟨N, h⟩ := uniform_components_of_submodule (restrictTotalDegree (Fin n) ℂ b)
  exact ⟨N, fun F hF => h F (fun p hp => (mem_restrictTotalDegree _ _ _).mpr (hF p hp))⟩

end ZilberPink.PrimeChart
