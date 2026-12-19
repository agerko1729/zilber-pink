import ZilberPink.GramVolumeAnchor
import ZilberPink.GramLeakRegister

namespace ZilberPink.GramVolume

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix GramLeak FrameTaylor
open scoped ComplexOrder MatrixOrder Kronecker
variable {I : Type} [Fintype I] [DecidableEq I]

theorem identity_cost : logVol (1 : Matrix I I ℂ) = Fintype.card I * Real.log 2 / 2 := by
  unfold logVol mass
  rw [conjTranspose_one,mul_one,← two_smul ℂ,det_smul,det_one,mul_one,norm_pow,Real.log_pow]
  norm_num

theorem relative_gram (T : Matrix I I ℂ) (X Y : Frame I) :
    relative T X Y * (relative T X Y)ᴴ = (Y⁻¹).val * (T*gram X*Tᴴ) * (Y⁻¹).valᴴ := by
  simp only [relative,gram,conjTranspose_mul,mul_assoc]

theorem leak_to_larger {X Y : Frame I} (h : gram X ≤ gram Y) :
    leak 1 X Y ≤ Fintype.card I * Real.log 2/2 := by
  rw [← identity_cost (I := I)]
  conv_rhs => rw [← relative_one Y]
  change leak 1 X Y ≤ leak 1 Y Y
  rw [leak_gram,leak_gram]
  simp only [one_mul,conjTranspose_one,mul_one]
  have hp := (gram_pos Y).add (gram_pos X)
  have hh : ((gram Y+gram Y)-(gram Y+gram X)).PosSemidef := by
    rw [add_sub_add_left_eq_sub]
    exact Matrix.le_iff.mp h
  exact div_le_div_of_nonneg_right (sub_le_sub_right (Real.log_le_log (norm_pos_iff.mpr (unit_det hp).ne_zero)
    (det_mono hp hh)) _) (by norm_num)

variable {G : Type} [Group G] [Fintype G] (ρ : G →* Equiv.Perm I) (X Y : Frame I)

theorem leak_from_anchor {Z : Frame I} (he : gram Z = ∑ g, translate ρ X g) :
    leak 1 Z Y ≤ ∑ g, leak ((ρ g)⁻¹.permMatrix ℂ) X Y := by
  let T := fun g => relative ((ρ g)⁻¹.permMatrix ℂ) X Y
  have hh : relative 1 Z Y * (relative 1 Z Y)ᴴ = ∑ g, T g * (T g)ᴴ := by
    rw [relative_gram,one_mul,conjTranspose_one,mul_one,he,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => (relative_gram _ _ _).symm
  change Real.log ‖(1 + relative 1 Z Y * (relative 1 Z Y)ᴴ).det‖/2 ≤ _
  rw [hh]
  exact logVol_sum _ T

theorem identity_repeat (d : ℕ) : leak 1 (copies d X) (copies d Y) = d*leak 1 X Y := by
  simpa only [one_kronecker_one] using leak_copies (1 : Matrix I I ℂ) d X Y

theorem identity_double (d : ℕ) : leak 1 (double (copies d X)) (double (copies d Y)) = 2*d*leak 1 X Y := by
  rw [← fromBlocks_one,leak_blocks,identity_repeat]
  ring

end
end ZilberPink.GramVolume
