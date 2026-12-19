import ZilberPink.ArithmeticFrameFunctions

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix
variable {J : Type} {m : ℕ}
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℂ

def columns (f : J → Mat m) : Matrix (Fin m) (J × Fin m) ℂ := fun i j => f j.1 i j.2
def rows (f : J → Mat m) : Matrix (J × Fin m) (Fin m) ℂ := fun i j => f i.1 i.2 j

theorem left_mul (f : J → Mat m) (A : Mat m) :
    columns (fun j => A * f j) = A * columns f := rfl

theorem right_mul (f : J → Mat m) (A : Mat m) :
    rows (fun j => f j * A) = rows f * A := rfl

variable [Fintype J]

theorem blocks (f g : J → Mat m) : columns f * rows g = ∑ j, f j * g j := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply]
  rfl

theorem columns_surjective {f : J → Mat m} {c : J → ℂ} (h : ∑ j, c j • f j = 1) :
    Surjective (columns f).mulVec := by
  have e : columns f * rows (fun j => c j • (1:Mat m)) = 1 := by
    rw [blocks]
    simpa only [mul_smul_comm,mul_one] using h
  exact fun v => ⟨(rows (fun j => c j • (1:Mat m))).mulVec v,by rw [mulVec_mulVec,e,one_mulVec]⟩

theorem rows_injective {f : J → Mat m} {c : J → ℂ} (h : ∑ j, c j • f j = 1) :
    Injective (rows f).mulVec := by
  have e : columns (fun j => c j • (1:Mat m)) * rows f = 1 := by
    rw [blocks]
    simpa only [smul_mul_assoc,one_mul] using h
  intro v w hw
  simpa only [mulVec_mulVec,e,one_mulVec] using congrArg (columns (fun j => c j • (1:Mat m))).mulVec hw

end
end ZilberPink.ArithmeticFrame
