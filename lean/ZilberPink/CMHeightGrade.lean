import ZilberPink.CMHeightSquares
import ZilberPink.CMHeightKernel
import ZilberPink.MXBlock
import ZilberPink.MTDirectSum

/-!
# Scaled gradings of direct sums

A single positive integer clears all the denominators. A bound
on it and on the entries of the scaled grading suffices even
when the quadratic radicals satisfy multiplicative relations.
-/

namespace ZilberPink.Legendre.CM

open Coordinates
noncomputable section
open HodgeSum
variable {r s : ℕ}

def GradeCost (X : Mat r) (H : ℕ) : Prop :=
  ∃ D : ℕ, 0 < D ∧ D ≤ H ∧ ∀ i j, IntSquare ((D:ℂ)*X i j) ∧ ‖(D:ℂ)*X i j‖ ≤ H

theorem GradeCost.mono {X : Mat r} {H K : ℕ} (h : GradeCost X H) (hK : H ≤ K) : GradeCost X K := by
  obtain ⟨D,hd,he,h⟩ := h
  exact ⟨D,hd,he.trans hK,fun i j => ⟨(h i j).1,(h i j).2.trans (Nat.cast_le.mpr hK)⟩⟩

theorem GradeCost.generators {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}
    {H : ℕ} (h : GradeCost (grade w a B) H) (hB : Polarized w a Q B) :
    ∃ (I : Type) (T : I → Matrix (Fin r) (Fin r) ℤ), Tensor.GradeSpan hB T ∧
      ∀ i s t, ‖(T i s t:ℂ)‖ ≤ (H:ℝ)^2 := by
  obtain ⟨D,hd,_,h⟩ := h
  let G := rational_pointGroup w a B hB.basis
  let L := lieSpace G
  let S := smallIntegral L ((H:ℝ)^2)
  refine ⟨S,Subtype.val,⟨fun i => i.property.1,?_⟩,fun i => i.property.2⟩
  rw [← Set.image_eq_range (fun A : Matrix (Fin r) (Fin r) ℤ => A.map (Int.castRingHom ℂ)) S]
  apply (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.mpr hd.ne' : (D:ℂ) ≠ 0)).mp
  exact mem_span_smallIntegral L H (fun σ _ h => G.map_mem_lie σ h)
    (L.smul_mem _ (grade_mem_lie w a B hB.basis)) (fun i j => (h i j).1) (fun i j => (h i j).2)

theorem grade_block (w : ℤ) (a : Fin r → ℤ) (b : Fin s → ℤ) {A : Mat r} {B : Mat s}
    (ha : A.det ≠ 0) (hb : B.det ≠ 0) :
    grade w (Fin.append a b) (block A B) = block (grade w a A) (grade w b B) := by
  have hd : Matrix.diagonal (fun i => ((2*Fin.append a b i-w:ℤ):ℂ)) =
      block (Matrix.diagonal (fun i => ((2*a i-w:ℤ):ℂ))) (Matrix.diagonal (fun i => ((2*b i-w:ℤ):ℂ))) := by
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp [Matrix.diagonal_apply,Fin.ext_iff] <;> omega
  unfold grade
  rw [hd,block_inv ha hb,block_mul,block_mul]

private theorem scale_entry {v : ℂ} {d e H K : ℕ}
    (hv : IntSquare ((d:ℂ)*v) ∧ ‖(d:ℂ)*v‖ ≤ H) (he : e ≤ K) :
    IntSquare ((↑(d*e):ℂ)*v) ∧ ‖(↑(d*e):ℂ)*v‖ ≤ ↑(H*K) := by
  rw [Nat.cast_mul,mul_right_comm]
  refine ⟨hv.1.mul (by simpa only [Int.cast_natCast] using IntSquare.intCast (e:ℤ)),?_⟩
  rw [norm_mul,Complex.norm_natCast,Nat.cast_mul]
  exact mul_le_mul hv.2 (Nat.cast_le.mpr he) (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem GradeCost.block {X : Mat r} {Y : Mat s} {H K : ℕ} (h : GradeCost X H) (g : GradeCost Y K) :
    GradeCost (HodgeSum.block X Y) (H*K) := by
  obtain ⟨d,hd,hh,h⟩ := h
  obtain ⟨e,he,hk,g⟩ := g
  refine ⟨d*e,Nat.mul_pos hd he,Nat.mul_le_mul hh hk,fun i j => ?_⟩
  induction i using Fin.addCases <;> induction j using Fin.addCases
  · rw [block_ll]
    exact scale_entry (h _ _) hk
  · rw [block_lr,mul_zero,norm_zero]
    exact ⟨⟨0,by simp⟩,Nat.cast_nonneg _⟩
  · rw [block_rl,mul_zero,norm_zero]
    exact ⟨⟨0,by simp⟩,Nat.cast_nonneg _⟩
  · rw [block_rr,mul_comm d e,mul_comm H K]
    exact scale_entry (g _ _) hh

end
end ZilberPink.Legendre.CM
