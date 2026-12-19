import ZilberPink.Arithmetic
import ZilberPink.MatrixWords
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Linear equations on matrix closures

Polynomial closure using the entries agrees with polynomial
closure using finite lists of linear functionals.
-/

namespace ZilberPink.Coordinates.MatrixWords

open Set

variable {r : ℕ} {S : Set (Mat r)} {A : Mat r}

private theorem linear_test (f : Mat r →ₗ[ℂ] ℂ) :
    ∃ p : Pol r, ∀ X, eval X p = f X := by
  refine ⟨∑ i, ∑ j, MvPolynomial.X (i, j) * MvPolynomial.C (f (Matrix.single i j 1)), fun X => ?_⟩
  conv_rhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [eval, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul]

theorem mem_affine_iff_inClosure : A ∈ affine S ↔ Arithmetic.InClosure ℂ S A := by
  constructor
  · intro ha d v p hp
    choose q hq using fun i => linear_test (v i)
    have he (T : Mat r) : eval T (MvPolynomial.bind₁ q p) = MvPolynomial.eval (fun i => v i T) p := by
      calc
        _ = MvPolynomial.eval (fun i => eval T (q i)) p := MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℂ) _ q p
        _ = _ := by simp only [hq]
    rw [← he]
    exact ha _ fun B hb => (he B).trans (hp B hb)
  · intro ha p hp
    let e : Fin r × Fin r ≃ Fin (r*r) := finProdFinEquiv
    let v : Fin (r*r) → Mat r →ₗ[ℂ] ℂ := fun i =>
      { toFun := fun T => T (e.symm i).1 (e.symm i).2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have he (T : Mat r) : MvPolynomial.eval (fun i => v i T) (MvPolynomial.rename e p) = eval T p := by
      rw [MvPolynomial.eval_rename]
      have hh : (fun i => v i T) ∘ e = fun ij => T ij.1 ij.2 := by
        funext ij
        change T (e.symm (e ij)).1 (e.symm (e ij)).2 = _
        rw [e.symm_apply_apply]
      rw [hh, eval]
    rw [← he]
    exact ha _ _ _ fun B hb => (he B).trans (hp B hb)

theorem affine_mem_span (hA : A ∈ affine S) : A ∈ Submodule.span ℂ S :=
  Arithmetic.closure_mem_span (mem_affine_iff_inClosure.mp hA)

theorem mapsTo_of_mem_affine {U : Submodule ℂ (Vec r)} (h : ∀ T ∈ S, MapsTo T.mulVec U U) (ha : A ∈ affine S) :
    MapsTo A.mulVec U U := by
  intro v hv
  have hh := affine_mem_span ha
  clear ha
  induction hh using Submodule.span_induction with
  | mem A hA => exact h A hA hv
  | zero => rw [Matrix.zero_mulVec]; exact U.zero_mem
  | add A B _ _ hA hB => rw [Matrix.add_mulVec]; exact U.add_mem hA hB
  | smul a A _ hA => rw [Matrix.smul_mulVec]; exact U.smul_mem a hA

end ZilberPink.Coordinates.MatrixWords
