import ZilberPink.GramVolumeExpansion

namespace ZilberPink.GramRadius

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix Energy.Hermitian GramVolume GramLeak
open scoped ComplexOrder
variable {r : ℕ}

theorem logdet_smul {M : Mat r} (hM : M.PosDef) {a : ℝ} (ha : 0 < a) :
    logdet (a • M) = r*Real.log a/2 + logdet M := by
  unfold logdet
  rw [det_smul_of_tower,Fintype.card_fin,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos ha _),
    Real.log_mul (pow_ne_zero _ ha.ne') (norm_ne_zero_iff.mpr (unit_det hM).ne_zero),Real.log_pow]
  ring

theorem weighted_test {M N : Mat r} (hm : M.PosDef) (hn : N.PosDef) {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ A : Mat r, A.PosSemidef → logdet (M+A)-logdet (N+A) ≤ c)
    {a : ℝ} (ha : 0 ≤ a) {B : Mat r} (hb : B.PosSemidef) :
    logdet (a • M+B)-logdet (a • N+B) ≤ c := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using hc
  let K := a⁻¹ • B
  have hk : K.PosSemidef := hb.smul (inv_nonneg.mpr ha.le)
  have hu (A : Mat r) (h : A.PosDef) : logdet (a • A+B) = r*Real.log a/2 + logdet (A+K) := by
    rw [← logdet_smul (h.add_posSemidef hk) ha,smul_add,show a • K = B from smul_inv_smul₀ ha.ne' B]
  rw [hu _ hm,hu _ hn,add_sub_add_left_eq_sub]
  exact he K hk

end
end ZilberPink.GramRadius
