import ZilberPink.GramFieldEllipsoid
import ZilberPink.GramVolumeJacobi

namespace ZilberPink.GramVolume

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix Energy.Hermitian GramField GramLeak
open scoped ComplexOrder
variable {r : ℕ} (X Y : Frame (Fin r))

theorem metric_pos : (metric X).PosDef :=
  PosDef.conjTranspose_mul_self _ (Matrix.mulVec_injective_iff_isUnit.mpr (X⁻¹).isUnit)

/-- The relative Gram volume can also be computed in terms of
the precision matrices defining the two norms. -/
theorem leak_metric (T : Mat r) :
    leak T X Y = logdet (Tᴴ*metric Y*T + metric X) - logdet (metric X) := by
  let A := (X⁻¹).val
  let V := relative T X Y
  have hv : V*A = (Y⁻¹).val*T := by simp [V,A,relative,mul_assoc]
  have he : Tᴴ*metric Y*T + metric X = Aᴴ*(1+Vᴴ*V)*A := by
    rw [mul_add,add_mul,mul_one,← mul_assoc Aᴴ Vᴴ,← conjTranspose_mul,mul_assoc ((V*A)ᴴ),hv,conjTranspose_mul]
    simp only [A,metric,mul_assoc,add_comm]
  have hd : ‖(Tᴴ*metric Y*T + metric X).det‖ = ‖(metric X).det‖ * mass V := by
    rw [he,det_mul,det_mul,mul_right_comm,← det_mul,norm_mul,det_one_add_mul_comm]
    rfl
  rw [logdet,logdet,hd,Real.log_mul (norm_ne_zero_iff.mpr (unit_det (metric_pos X)).ne_zero) (mass_pos V).ne',
    add_div,add_sub_cancel_left]
  rfl

end
end ZilberPink.GramVolume
