import ZilberPink.GramLeakEllipsoid
import ZilberPink.CauchyJetRows
import Mathlib.LinearAlgebra.Matrix.Kronecker

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix FrameTaylor
open scoped Kronecker
variable {I : Type} [Fintype I] [DecidableEq I] {d l k : ℕ}

def copies (d : ℕ) (X : Frame I) : Frame (Modes I d) where
  val := (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ X.val
  inv := (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (X⁻¹).val
  val_inv := by rw [← mul_kronecker_mul,mul_one,Units.mul_inv,one_kronecker_one]
  inv_val := by rw [← mul_kronecker_mul,mul_one,Units.inv_mul,one_kronecker_one]

def onModes (I : Type) [DecidableEq I] (B : Matrix (Fin d) (Fin l) ℂ) : Matrix (Modes I d) (Modes I l) ℂ :=
  B ⊗ₖ (1 : Matrix I I ℂ)

theorem onModes_mul (A : Matrix (Fin d) (Fin l) ℂ) (B : Matrix (Fin l) (Fin k) ℂ) :
    onModes I (A*B) = onModes I A * onModes I B := by
  simp only [onModes,← mul_kronecker_mul,mul_one]

theorem relative_modes (X : Frame I) (A : Matrix (Fin d) (Fin l) ℂ) :
    relative (onModes I A) (copies l X) (copies d X) = onModes I A := by
  change ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (X⁻¹).val) * (A ⊗ₖ 1) *
    ((1 : Matrix (Fin l) (Fin l) ℂ) ⊗ₖ X.val) = _
  rw [← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_one,Units.inv_mul]
  rfl

theorem onModes_apply (B : Matrix (Fin d) (Fin l) ℂ) (v : Modes I l → ℂ) (a : Fin d) (i : I) :
    (onModes I B).mulVec v (a,i) = ∑ b, B a b * v (b,i) := by
  change (∑ j : Fin l × I, onModes I B (a,i) j * v j) = _
  rw [Fintype.sum_prod_type]
  simp [onModes,Matrix.one_apply]

def scale (I : Type) [DecidableEq I] (a : Fin d → ℂ) := onModes I (Matrix.diagonal a)

theorem scale_apply (a : Fin d → ℂ) (v : Modes I d → ℂ) (j : Fin d) (i : I) :
    (scale I a).mulVec v (j,i) = a j * v (j,i) := by
  simp [scale,onModes_apply,diagonal_apply]

theorem scale_cancel (a b : Fin d → ℂ) (h : ∀ j, a j*b j = 1) : scale I a * scale I b = 1 := by
  apply ext_iff_mulVec.mpr
  intro v
  rw [← mulVec_mulVec,one_mulVec]
  funext ⟨j,i⟩
  rw [scale_apply,scale_apply,← mul_assoc,h,one_mul]

end
end ZilberPink.GramLeak
