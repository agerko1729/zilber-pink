import ZilberPink.GramLeakOrder
import ZilberPink.GramLeakAnchor

namespace ZilberPink.GramVolume

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix GramLeak
open scoped ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]

/-- A single increment after the positive matrix H has been
adjoined is bounded by the same increment at zero. -/
theorem increment {H : Matrix I I ℂ} (h : H.PosSemidef) (T : Matrix I I ℂ) :
    ‖(1+H+T*Tᴴ).det‖ ≤ ‖(1+H).det‖*mass T := by
  let A := 1+H
  have ha : A.PosDef := PosDef.one.add_posSemidef h
  have he : A+T*Tᴴ = A*(1+(A⁻¹*T)*Tᴴ) := by
    rw [mul_add,mul_one,← mul_assoc,← mul_assoc,mul_nonsing_inv _ (unit_det ha),one_mul]
  have hn : (1+Tᴴ*T - (1+Tᴴ*A⁻¹*T)).PosSemidef := by
    rw [show (1+Tᴴ*T - (1+Tᴴ*A⁻¹*T)) = Tᴴ*(1-A⁻¹)*T by noncomm_ring]
    exact (inv_le_one h).conjTranspose_mul_mul_same T
  have hd := det_mono (PosDef.one.add_posSemidef (ha.inv.posSemidef.conjTranspose_mul_mul_same T)) hn
  change ‖(A+T*Tᴴ).det‖ ≤ _
  rw [he,det_mul,norm_mul,det_one_add_mul_comm,← mul_assoc]
  rw [det_one_add_mul_comm Tᴴ T] at hd
  exact mul_le_mul_of_nonneg_left hd (norm_nonneg _)

theorem logVol_sum {G : Type} (S : Finset G) (T : G → Matrix I I ℂ) :
    Real.log ‖(1 + ∑ g ∈ S, T g * (T g)ᴴ).det‖/2 ≤ ∑ g ∈ S, logVol (T g) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert g S hn ih =>
    let H := ∑ i ∈ S, T i * (T i)ᴴ
    have ha : H.PosSemidef := posSemidef_sum _ fun _ _ => posSemidef_self_mul_conjTranspose _
    have hb := ha.add (posSemidef_self_mul_conjTranspose (T g))
    have hp : 0 < ‖(1+H+T g*(T g)ᴴ).det‖ := by rw [add_assoc];exact zero_lt_one.trans_le (one_le_det hb)
    have h := Real.log_le_log hp (increment ha (T g))
    rw [Real.log_mul (zero_lt_one.trans_le (one_le_det ha)).ne' (mass_pos _).ne'] at h
    rw [Finset.sum_insert hn,Finset.sum_insert hn,add_comm (T g * _),← add_assoc]
    change _ ≤ Real.log (mass (T g))/2 + _
    unfold H at h
    linarith only [ih,h]

end
end ZilberPink.GramVolume
