import ZilberPink.GramLeakOrder

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix
open scoped ComplexOrder
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]

/-- The squared determinant volume of the row array [1 T]. -/
def mass (T : Matrix I J ℂ) := ‖(1+T*Tᴴ).det‖

/-- Total Euclidean log volume added to the target. -/
def logVol (T : Matrix I J ℂ) := Real.log (mass T) / 2

theorem one_le_mass (T : Matrix I J ℂ) : 1 ≤ mass T :=
  one_le_det (posSemidef_self_mul_conjTranspose T)

theorem mass_pos (T : Matrix I J ℂ) : 0 < mass T := zero_lt_one.trans_le (one_le_mass T)

theorem logVol_nonneg (T : Matrix I J ℂ) : 0 ≤ logVol T := div_nonneg (Real.log_nonneg (one_le_mass T)) (by norm_num)

variable [DecidableEq J]

theorem mass_mul (S : Matrix I J ℂ) (T : Matrix J K ℂ) : mass (S*T) ≤ mass S * mass T := by
  let H := 1+T*Tᴴ
  have hd : H.PosDef := PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose T)
  have h₁ : (1 + S*H*Sᴴ - (1+(S*T)*(S*T)ᴴ)).PosSemidef := by
    rw [show 1 + S*H*Sᴴ - (1+(S*T)*(S*T)ᴴ) = S*Sᴴ by
      simp only [H,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,conjTranspose_mul,Matrix.mul_assoc]; abel]
    exact posSemidef_self_mul_conjTranspose S
  have h₂ : (1+Sᴴ*S - (H⁻¹+Sᴴ*S)).PosSemidef := by
    rw [add_sub_add_right_eq_sub]
    exact inv_le_one (posSemidef_self_mul_conjTranspose T)
  have he : 1 + Sᴴ*(S*H) = (H⁻¹+Sᴴ*S)*H := by
    rw [Matrix.add_mul,Matrix.nonsing_inv_mul _ (unit_det hd),Matrix.mul_assoc]
  calc
    _ ≤ ‖(1+S*H*Sᴴ).det‖ := det_mono (PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose _)) h₁
    _ = ‖(H⁻¹+Sᴴ*S).det‖ * ‖H.det‖ := by rw [det_one_add_mul_comm,he,det_mul,norm_mul]
    _ ≤ ‖(1+Sᴴ*S).det‖ * ‖H.det‖ := mul_le_mul_of_nonneg_right
      (det_mono (hd.inv.add_posSemidef (posSemidef_conjTranspose_mul_self S)) h₂) (norm_nonneg _)
    _ = _ := by rw [det_one_add_mul_comm];rfl

theorem logVol_mul (S : Matrix I J ℂ) (T : Matrix J K ℂ) : logVol (S*T) ≤ logVol S + logVol T := by
  have h := Real.log_le_log (mass_pos _) (mass_mul S T)
  rw [Real.log_mul (mass_pos S).ne' (mass_pos T).ne'] at h
  unfold logVol
  linarith

theorem inverse {T : Matrix I I ℂ} (h : T.det = 1) : logVol T⁻¹ = logVol T := by
  have hu : IsUnit T.det := by rw [h];exact isUnit_one
  have he : T*(1+T⁻¹*(T⁻¹)ᴴ)*Tᴴ = 1+T*Tᴴ := by
    rw [mul_add,mul_one,← mul_assoc,mul_nonsing_inv _ hu,one_mul,add_mul,← conjTranspose_mul,
      mul_nonsing_inv _ hu,conjTranspose_one,add_comm]
  unfold logVol mass
  rw [← he,det_mul,det_mul,det_conjTranspose,h,star_one,one_mul,mul_one]

end
end ZilberPink.GramLeak
