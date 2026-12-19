import ZilberPink.ABWVectors
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Integral coordinates on the dyadic lattice

The pair of mutually dual integral families gives a
unimodular change of lattice coordinates. Coordinate
submodules are saturated and have explicit annihilators.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace ShortRows

variable {q n : ℕ}

structure Frame (q : ℕ) where
  vec : Fin q → ZVec q
  cov : Fin q → ZVec q
  pairing : ∀ i j, dotProduct (cov i) (vec j) = if i = j then 1 else 0

namespace Frame

def standard (q : ℕ) : Frame q where
  vec i := Pi.single i 1
  cov i := Pi.single i 1
  pairing i j := by simp [Pi.single_apply,eq_comm]

variable (F : Frame q)

def weight : ℕ := size F.vec + size F.cov

theorem vec_bound (j) : height (F.vec j) ≤ F.weight := (height_le_size _ _).trans (Nat.le_add_right _ _)

theorem cov_bound (j) : height (F.cov j) ≤ F.weight := (height_le_size _ _).trans (Nat.le_add_left _ _)

def eval (j : Fin q) : Space q →ₗ[R] R := test (F.cov j)

theorem eval_vec (i j) : F.eval i (column (F.vec j)) = if i = j then 1 else 0 := by
  rw [eval,test_column,F.pairing]
  split <;> simp

theorem expand (v : Space q) : ∑ i, F.eval i v • column (F.vec i) = v := by
  let M : Matrix (Fin q) (Fin q) R := fun i => column (F.cov i)
  let N : Matrix (Fin q) (Fin q) R := fun i j => column (F.vec j) i
  have he : M*N = 1 := by ext i j; exact F.eval_vec i j
  have hh : N.mulVec (M.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec,mul_eq_one_comm.mp he,Matrix.one_mulVec]
  funext j
  rw [Finset.sum_apply,← congrFun hh j]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def space (J : Finset (Fin q)) : Submodule R (Space q) :=
  Submodule.span R ((column ∘ F.vec) '' (J : Set (Fin q)))

theorem vec_mem {J : Finset (Fin q)} {i : Fin q} (hi : i ∈ J) : column (F.vec i) ∈ F.space J :=
  Submodule.subset_span ⟨i,hi,rfl⟩

theorem mem_space {J : Finset (Fin q)} {v : Space q} : v ∈ F.space J ↔ ∀ i ∉ J, F.eval i v = 0 := by
  constructor
  · intro hv i hi
    suffices h : F.space J ≤ (F.eval i).ker from h hv
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change F.eval i (column (F.vec j)) = 0
    rw [eval_vec,if_neg (show i ≠ j from fun he => hi (he.symm ▸ hj))]
  intro hv
  rw [← F.expand v]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : i ∈ J
  · exact (F.space J).smul_mem _ (F.vec_mem hi)
  rw [hv i hi,zero_smul]
  exact Submodule.zero_mem _

theorem saturated (J : Finset (Fin q)) : saturation (F.space J) ≤ F.space J := by
  rintro v ⟨t,ht,hv⟩
  refine F.mem_space.mpr fun i hi => ?_
  have he := F.mem_space.mp hv i hi
  rw [map_smul,smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left ht

theorem space_eq {G : Frame q} {J : Finset (Fin q)} (h : ∀ j ∈ J, F.vec j = G.vec j) :
    F.space J = G.space J := by
  unfold space
  rw [Set.image_congr (show Set.EqOn (column ∘ F.vec) (column ∘ G.vec) (↑J) from fun i hi => congrArg column (h i hi))]

end Frame

end ShortRows

end
end ZilberPink.DyadicOrbit
