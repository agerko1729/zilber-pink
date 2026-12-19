import ZilberPink.GramVolumeTest
import ZilberPink.GramVolumeDual

namespace ZilberPink.GramVolume

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix GramLeak GramField Energy.Hermitian
open scoped ComplexOrder
variable {r : ℕ} (X Y : Frame (Fin r))

private theorem change_logdet {H : Mat r} (h : H.PosDef) :
    logdet (X.valᴴ*H*X.val) = 2*logdet X.val + logdet H := by
  have hx := ((isUnit_iff_isUnit_det _).mp X.isUnit).ne_zero
  have hv : ‖X.val.det‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hH : ‖H.det‖ ≠ 0 := norm_ne_zero_iff.mpr (unit_det h).ne_zero
  unfold logdet
  rw [det_mul,det_mul,det_conjTranspose,norm_mul,norm_mul,norm_star,
    Real.log_mul (mul_ne_zero hv hH) hv,Real.log_mul hv hH]
  ring

theorem expansion {T : Mat r} (hT : (Tᴴ*metric Y*T).PosDef) {L : ℝ}
    (h : ∀ B : Mat r, B.PosSemidef → logdet (Tᴴ*metric Y*T+B) - logdet (metric X+B) ≤ L) :
    positive (relative T X Y) ≤ L := by
  refine positive_of_tests _ fun B hB => ?_
  let K := (X⁻¹).valᴴ*B*(X⁻¹).val
  have hK : K.PosSemidef := hB.conjTranspose_mul_mul_same _
  have he : X.valᴴ*(X⁻¹).valᴴ = 1 := by rw [← conjTranspose_mul,Units.inv_mul,conjTranspose_one]
  have hk : X.valᴴ*K*X.val = B := by
    unfold K
    rw [← mul_assoc,← mul_assoc,he,one_mul,mul_assoc,Units.inv_mul,mul_one]
  have ht : X.valᴴ*(Tᴴ*metric Y*T+K)*X.val = (relative T X Y)ᴴ*relative T X Y+B := by
    rw [mul_add,add_mul,hk]
    simp only [metric,relative,conjTranspose_mul,mul_assoc]
  have hu : X.valᴴ*(metric X+K)*X.val = 1+B := by
    rw [mul_add,add_mul,hk,metric,← mul_assoc,he,one_mul,Units.inv_mul]
  rw [← ht,← hu,change_logdet X (hT.add_posSemidef hK),change_logdet X ((metric_pos X).add_posSemidef hK)]
  linarith only [h K hK]

end
end ZilberPink.GramVolume
