import ZilberPink.GramLeakModes
import ZilberPink.CauchyGateSteps

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix FrameTaylor
open scoped Kronecker
variable {I : Type} {d l k : ℕ}

def block (T : Matrix (Modes I d) (Modes I l) ℂ) (a : Fin d) (b : Fin l) : Matrix I I ℂ :=
  fun i j => T (a,i) (b,j)

theorem block_ext {T U : Matrix (Modes I d) (Modes I l) ℂ}
    (h : ∀ a b, block T a b = block U a b) : T = U := by
  ext ⟨a,i⟩ ⟨b,j⟩
  exact congrFun (congrFun (h a b) i) j

variable [Fintype I]

theorem block_mul (T : Matrix (Modes I d) (Modes I l) ℂ)
    (U : Matrix (Modes I l) (Modes I k) ℂ) (a : Fin d) (b : Fin k) :
    block (T*U) a b = ∑ i, block T a i * block U i b := by
  ext x y
  simp only [block,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type]

theorem block_left (T : Matrix (Modes I d) (Modes I l) ℂ) (U : Matrix I I ℂ) (a : Fin d) (b : Fin l) :
    block (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ U)*T) a b = U * block T a b := by
  ext x y
  simp [block,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

theorem block_right (T : Matrix (Modes I d) (Modes I l) ℂ) (U : Matrix I I ℂ) (a : Fin d) (b : Fin l) :
    block (T*((1 : Matrix (Fin l) (Fin l) ℂ) ⊗ₖ U)) a b = block T a b * U := by
  ext x y
  simp [block,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

variable [DecidableEq I]

theorem block_relative (T : Matrix (Modes I d) (Modes I l) ℂ) (X Y : Frame I) (a : Fin d) (b : Fin l) :
    block (relative T (copies l X) (copies d Y)) a b = relative (block T a b) X Y := by
  change block (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (Y⁻¹).val) * T *
    ((1 : Matrix (Fin l) (Fin l) ℂ) ⊗ₖ X.val)) _ _ = _
  rw [block_right,block_left]
  rfl

variable {G : Type} [Group G] (ρ : G →* Equiv.Perm I)

def operator (F : Matrix (Fin d) (Fin l) (MonoidAlgebra ℂ G)) : Matrix (Modes I d) (Modes I l) ℂ :=
  fun i j => ArithmeticFrame.permute ℂ ρ (F i.1 j.1) i.2 j.2

theorem operator_mul (F : Matrix (Fin d) (Fin l) (MonoidAlgebra ℂ G))
    (H : Matrix (Fin l) (Fin k) (MonoidAlgebra ℂ G)) :
    operator ρ (F*H) = operator ρ F * operator ρ H := by
  refine block_ext fun i j => ?_
  rw [block_mul]
  change ArithmeticFrame.permute ℂ ρ (∑ b, F i b * H b j) = _
  simp only [map_sum,map_mul]
  rfl

end
end ZilberPink.GramLeak
