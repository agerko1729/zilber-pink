import ZilberPink.GramLeakBlocks
import ZilberPink.GramLeakEllipsoid

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix FrameTaylor
open scoped Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem gram_copies (d : ℕ) (X : Frame I) :
    gram (copies d X) = (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ gram X := by
  change (1 ⊗ₖ X.val)*(1 ⊗ₖ X.val)ᴴ = _
  rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,mul_one]
  rfl

theorem leak_of_intertwine {T : Matrix I J ℂ} {X : Frame J} {Y : Frame I}
    (h : T * gram X = gram Y * T) : leak T X Y = logVol T := by
  have hn : ‖(gram Y).det‖ ≠ 0 := by
    rw [norm_ne_zero_iff,gram,det_mul,det_conjTranspose]
    have hy := ((isUnit_iff_isUnit_det _).mp Y.isUnit).ne_zero
    exact mul_ne_zero hy (star_ne_zero.mpr hy)
  have he : gram Y + T*gram X*Tᴴ = gram Y * (1+T*Tᴴ) := by
    rw [h,Matrix.mul_add,Matrix.mul_one,Matrix.mul_assoc]
  rw [leak_gram,he,det_mul,norm_mul]
  change (Real.log (‖(gram Y).det‖ * mass T) - _) / 2 = _
  rw [Real.log_mul hn (mass_pos T).ne',add_sub_cancel_left]
  rfl

/-- A parallel ellipsoid has a covariance invariant under the
specified permutations. -/
def Parallel {G : Type} [Group G] (ρ : G →* Equiv.Perm I) (X : Frame I) : Prop :=
  ∀ g, Commute ((ρ g)⁻¹.permMatrix ℂ) (gram X)

theorem Parallel.intertwine {G : Type} [Group G] [Fintype G] {ρ : G →* Equiv.Perm I} {X : Frame I}
    (hX : Parallel ρ X) {d l : ℕ} (F : Matrix (Fin d) (Fin l) (MonoidAlgebra ℂ G)) :
    operator ρ F * gram (copies l X) = gram (copies d X) * operator ρ F := by
  rw [gram_copies,gram_copies]
  refine block_ext fun i j => ?_
  rw [block_right,block_left]
  change ArithmeticFrame.permute ℂ ρ (F i j) * gram X = gram X * ArithmeticFrame.permute ℂ ρ (F i j)
  rw [ArithmeticFrame.permute_sum,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [smul_mul_assoc,mul_smul_comm,(hX g).eq]

/-- Comparison with any auxiliary frames, charged once at each end. -/
theorem change_frame (T : Matrix I J ℂ) (X X' : Frame J) (Y Y' : Frame I) :
    leak T X Y ≤ leak 1 X X' + leak T X' Y' + leak 1 Y' Y := by
  have h₁ := leak_mul T (1 : Matrix J J ℂ) X X' Y
  have h₂ := leak_mul (1 : Matrix I I ℂ) T X' Y' Y
  rw [Matrix.mul_one] at h₁
  rw [Matrix.one_mul] at h₂
  linarith only [h₁,h₂]

end
end ZilberPink.GramLeak
