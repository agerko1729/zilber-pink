import ZilberPink.OWSymmetric
import Mathlib.Data.Matrix.Basis

/-!
# Symmetrizing endomorphisms in word coordinates

Every elementary word matrix is a scalar multiple of a tensor
of elementary matrices. Symmetrization therefore lands in the
linear span of diagonal tensor powers.
-/

namespace ZilberPink.OrbitDescent

noncomputable section

variable {α ι K : Type*} [Field K]

def relabel (s : Equiv.Perm α) :
    Matrix (α → ι) (α → ι) K →ₗ[K] Matrix (α → ι) (α → ι) K where
  toFun A i j := A (i ∘ s.symm) (j ∘ s.symm)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Field K] in
lemma perm_inv (s : Equiv.Perm α) (u : (α → ι) → K) : perm s.symm (perm s u) = u := by
  funext i
  simp [perm, Function.comp_def]

variable [Fintype α]

lemma relabel_tensor (s : Equiv.Perm α) (u : α → Matrix ι ι K) :
    relabel s (tensor u) = tensor (u ∘ s) := by
  ext i j
  change (∏ k, u k (i (s.symm k)) (j (s.symm k))) = ∏ k, u (s k) (i k) (j k)
  rw [← Equiv.prod_comp s (fun k => u k (i (s.symm k)) (j (s.symm k)))]
  simp

private lemma tensor_single [DecidableEq ι] (i j : α → ι) :
    tensor (fun k => Matrix.single (i k) (j k) (1 : K)) = Matrix.single i j 1 := by
  classical
  ext x y
  change (∏ k, Matrix.single (i k) (j k) (1 : K) (x k) (y k)) = Matrix.single i j 1 x y
  by_cases h : i = x ∧ j = y
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [Matrix.single_apply_of_ne i j _ x y h]
    obtain ⟨k, hk⟩ : ∃ k, ¬ (i k = x k ∧ j k = y k) := by
      by_contra! he
      exact h ⟨funext fun k => (he k).1, funext fun k => (he k).2⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.single_apply_of_ne _ _ _ _ _ hk)

variable [DecidableEq α] [Fintype ι]

lemma relabel_mulVec (s : Equiv.Perm α) (A : Matrix (α → ι) (α → ι) K) (u : (α → ι) → K) :
    (relabel s A).mulVec u = perm s.symm (A.mulVec (perm s u)) := by
  funext i
  let e := Equiv.arrowCongr s (Equiv.refl ι)
  change (∑ j, A (i ∘ s.symm) (j ∘ s.symm) * u j) = ∑ j, A (i ∘ s.symm) j * u (j ∘ s)
  rw [← Equiv.sum_comp e (fun j => A (i ∘ s.symm) j * u (j ∘ s))]
  apply Finset.sum_congr rfl
  intro j _
  change _ = A (i ∘ s.symm) (j ∘ s.symm) * u ((j ∘ s.symm) ∘ s)
  simp [Function.comp_def]

theorem sum_relabel_mem (A : Matrix (α → ι) (α → ι) K) :
    ∑ s : Equiv.Perm α, relabel s A ∈
      Submodule.span K (Set.range (power α : Matrix ι ι K → _)) := by
  classical
  let U := Submodule.span K (Set.range (power α : Matrix ι ι K → _))
  induction A using Matrix.induction_on' with
  | h_zero => simp
  | h_add A B hA hB =>
    simp only [map_add, Finset.sum_add_distrib]
    exact U.add_mem hA hB
  | h_std_basis i j a =>
    have he : Matrix.single i j a = a • tensor (fun k => Matrix.single (i k) (j k) (1 : K)) := by
      rw [tensor_single, Matrix.smul_single, smul_eq_mul, mul_one]
    simp only [he, map_smul, relabel_tensor, ← Finset.smul_sum]
    exact U.smul_mem a (sum_tensor_mem _)

end

end ZilberPink.OrbitDescent
