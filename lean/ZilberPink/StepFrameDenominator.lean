import ZilberPink.StepFrameProjector

/-!
# Polynomial numerator of a filtration projector over a common denominator
-/

namespace ZilberPink.Coordinates.JointCusp.StepFrame

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix SplitAnalytic
variable {r : ℕ} {w : ℤ} (a : Fin r → ℤ) (τ : Equiv.Perm (Fin r)) (p : ℤ) (L : Mat r)

def levels : Finset ℤ := (Finset.univ.image a) ∪ (Finset.univ.image fun i => a i + 1)

theorem levels_mem {q : ℤ} (h : q ∈ Finset.univ.image a) : q ∈ levels a ∧ q+1 ∈ levels a := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
  exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
    Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i => a i+1) (Finset.mem_univ j))⟩

def denominator := ∏ q ∈ levels a, (matrix a τ q L).det^2

def projected :=
  let M := matrix a τ p L
  ((∏ q ∈ (levels a).erase p, (matrix a τ q L).det^2) * M.det) •
    (M * select a p * M.adjugate)

theorem projected_eq (hp : p ∈ levels a) (hd : (matrix a τ p L).det ≠ 0) :
    projected a τ p L = denominator a τ L • projector a (matrix a τ p L) p := by
  let M := matrix a τ p L
  have he : denominator a τ L = (∏ q ∈ (levels a).erase p, (matrix a τ q L).det^2) * M.det^2 :=
    (Finset.prod_erase_mul _ _ hp).symm
  have hh : M.det^2 * M.det⁻¹ = M.det := by rw [pow_two,mul_assoc,mul_inv_cancel₀ hd,mul_one]
  change _ = denominator a τ L • (M * select a p * M⁻¹)
  rw [he,Matrix.inv_def,Ring.inverse_eq_inv,mul_smul_comm,smul_smul,mul_assoc,hh]
  rfl
end
end ZilberPink.Coordinates.JointCusp.StepFrame
