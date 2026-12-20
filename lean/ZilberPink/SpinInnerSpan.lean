import ZilberPink.Hodge
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# An infinitesimal matrix is determined by pair traces against a spanning family
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
variable {r : ℕ} {I : Type*}

variable (b d : I → Mat r) (hb : Submodule.span ℂ (range b) = ⊤)

include hb in
theorem exists_scalar (E : Mat r) (hE : ∀ i, E*b i = b i*E) : ∃ t : ℂ, E = t • 1 := by
  have ht (X : Mat r) : E*X = X*E := by
    have h : X ∈ Submodule.span ℂ (range b) := by rw [hb];trivial
    induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨i,rfl⟩ := h;exact hE i
    | zero => simp
    | add _ _ _ _ hu hv => rw [mul_add,add_mul,hu,hv]
    | smul _ _ _ h => rw [mul_smul_comm,smul_mul_assoc,h]
  cases r with
  | zero => exact ⟨0,Matrix.ext fun i => Fin.elim0 i⟩
  | succ r =>
    refine ⟨E 0 0,Matrix.ext fun i j => ?_⟩
    have h := congrArg (fun A : Mat (r+1) => A i 0) (ht (Matrix.single j 0 1))
    by_cases he : i = j
    · subst i
      simpa [Matrix.mul_single_apply_same,Matrix.single_mul_apply_same] using h
    dsimp only at h
    rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ he] at h
    simpa [Matrix.mul_single_apply_same,he] using h

namespace Inner
def Matches (X D : Mat r) : Prop := ∀ i, Matrix.trace (d i*X+b i*D) = 0

variable {b d} {X D Y E : Mat r}

theorem Matches.add (h : Matches b d X D) (k : Matches b d Y E) : Matches b d (X+Y) (D+E) := by
  intro i
  rw [mul_add,mul_add,add_add_add_comm,Matrix.trace_add,h,k,add_zero]

theorem Matches.smul (h : Matches b d X D) (a : ℂ) : Matches b d (a • X) (a • D) := by
  intro i
  rw [mul_smul_comm,mul_smul_comm,←smul_add,Matrix.trace_smul,h,smul_zero]

include hb in
theorem Matches.unique (h : Matches b d X D) (k : Matches b d X E) : D = E := by
  refine Matrix.ext_iff_trace_mul_left.mpr fun A => ?_
  have hA : A ∈ Submodule.span ℂ (range b) := by rw [hb];trivial
  induction hA using Submodule.span_induction with
  | mem _ ha =>
    obtain ⟨i,rfl⟩ := ha
    have hi := (h i).trans (k i).symm
    rw [Matrix.trace_add,Matrix.trace_add] at hi
    exact add_left_cancel hi
  | zero => simp
  | add _ _ _ _ hu hv => rw [add_mul,add_mul,Matrix.trace_add,Matrix.trace_add,hu,hv]
  | smul _ _ _ hh => rw [smul_mul_assoc,smul_mul_assoc,Matrix.trace_smul,Matrix.trace_smul,hh]

end Inner

end
end ZilberPink.Fuchsian.SpinSquare
