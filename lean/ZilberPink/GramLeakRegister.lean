import ZilberPink.GramLeakParallel
import ZilberPink.GramLeakShort

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix CauchyGate FrameTaylor
open scoped Kronecker
variable {I : Type} [Fintype I] [DecidableEq I]

theorem logVol_copies (T : Matrix I I ℂ) (d : ℕ) :
    logVol ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ T) = d*logVol T := by
  let D : Matrix (Fin d) (Fin d) ℂ := 1
  have he : mass (D ⊗ₖ T) = (mass T)^d := by
    unfold mass D
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,mul_one,
      ← one_kronecker_one,← kronecker_add,det_kronecker,det_one,one_pow,one_mul,norm_pow,Fintype.card_fin]
  rw [logVol,he,Real.log_pow,logVol,mul_div_assoc]

theorem leak_copies (T : Matrix I I ℂ) (d : ℕ) (X Y : Frame I) :
    leak ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ T) (copies d X) (copies d Y) = d * leak T X Y := by
  change logVol (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (Y⁻¹).val) *
    (1 ⊗ₖ T) * (1 ⊗ₖ X.val)) = _
  rw [← mul_kronecker_mul,← mul_kronecker_mul,mul_one,mul_one,logVol_copies]
  rfl

theorem leak_register (e : Equiv.Perm I) (d : ℕ) (X Y : Frame I) :
    leak (register I d e) (copies d X) (copies d Y) = d * leak (e⁻¹.permMatrix ℂ) X Y := by
  rw [register_modes,leak_copies]

theorem logVol_blocks (T U : Matrix I I ℂ) :
    logVol (fromBlocks T 0 0 U) = logVol T + logVol U := by
  have he : mass (fromBlocks T 0 0 U) = mass T * mass U := by
    unfold mass
    rw [fromBlocks_conjTranspose,fromBlocks_multiply,← fromBlocks_one,fromBlocks_add]
    simp
  rw [logVol,he,Real.log_mul (mass_pos T).ne' (mass_pos U).ne',add_div]
  rfl

theorem leak_blocks (T U : Matrix I I ℂ) (X Y : Frame I) :
    leak (fromBlocks T 0 0 U) (double X) (double Y) = leak T X Y + leak U X Y := by
  have hb : relative (fromBlocks T 0 0 U) (double X) (double Y) =
      fromBlocks (relative T X Y) 0 0 (relative U X Y) := by
    change fromBlocks (Y⁻¹).val 0 0 (Y⁻¹).val * fromBlocks T 0 0 U * fromBlocks X.val 0 0 X.val = _
    simp [relative,fromBlocks_multiply]
  rw [leak,hb,logVol_blocks]
  rfl

def movement (e : Equiv.Perm I) (X : Frame I) :=
  leak (e⁻¹.permMatrix ℂ) X X + leak (e.permMatrix ℂ) X X

theorem movement_nonneg (e : Equiv.Perm I) (X : Frame I) : 0 ≤ movement e X :=
  add_nonneg (leak_nonneg ..) (leak_nonneg ..)

theorem leak_ideal (e : Equiv.Perm I) (d : ℕ) (X : Frame I) :
    leak (ideal d e) (double (copies d X)) (double (copies d X)) = d*movement e X := by
  rw [ideal,leak_blocks,leak_register,leak_register,inv_inv,movement,mul_add]

end
end ZilberPink.GramLeak
