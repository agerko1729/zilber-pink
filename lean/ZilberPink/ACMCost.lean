import ZilberPink.ACMLow
import ZilberPink.ACMEntropy
import ZilberPink.ACFMarkers

/-!
# Positive normalized entropy of the initial digits

With the parameter used in the obstruction the cost
is independent of the depth and of the number of copies,
provided both are positive. We normalize per real copy.
-/

namespace ZilberPink.DyadicOrbit.Readings

noncomputable section

namespace Scalar

variable {h s : ℕ} (b : ℕ)

open SubspaceDetection

def scale (q s b : ℕ) : ℝ := b * Real.log (parameter q s)

theorem scale_eq (q s : ℕ) : scale q s b = (2*(q:ℝ)^2+1) * ((b:ℝ) * s * Real.log 2) := by
  simp only [scale,parameter,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem scale_pos {q : ℕ} (hb : 0 < b) (hs : 0 < s) : 0 < scale q s b := by
  rw [scale_eq]
  positivity

theorem log_card (s : ℕ) : Real.log (Fintype.card (Copies s b)) = (b:ℝ) * s * Real.log 2 := by
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  simp only [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,mul_assoc]

theorem loss_initial {q : ℕ} (hb : 0 < b) (hs : 0 < s) :
    loss (fun _ : Copies s b => (0 : Copies s b)) / scale q s b = (2*(q:ℝ)^2+1)⁻¹ := by
  rw [loss_const,log_card,scale_eq]
  have hl : (b:ℝ) * s * Real.log 2 ≠ 0 := by positivity
  rw [div_eq_mul_inv,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ hl,one_mul]

end Scalar

end

end ZilberPink.DyadicOrbit.Readings
