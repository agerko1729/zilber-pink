import ZilberPink.PhysicalIndexSimilarity
import ZilberPink.ScottMatrices
import ZilberPink.HodgeResidueIntertwiner

/-!
# Centralizer dimensions for the normalized logarithm
-/

namespace ZilberPink.Fuchsian.Physical

open Matrix Coordinates HodgeMinors
open Scott (codim)
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {T A B : Mat r}

theorem codim_scale (A : Mat r) {c : ℂ} (hc : c ≠ 0) : codim (c • A) = codim A := by
  apply le_antisymm
  · apply Scott.codim_mono
    intro X h
    rw [smul_mul_assoc,mul_smul_comm,h]
  apply Scott.codim_mono
  intro X h
  rw [smul_mul_assoc,mul_smul_comm] at h
  exact (smul_right_inj hc).mp h

private theorem codim_le_conjugate (A : Mat r) (hT : T.det ≠ 0) : codim (T⁻¹*A*T) ≤ codim A := by
  let F := (LinearMap.mulLeft ℂ T⁻¹).comp (LinearMap.mulRight ℂ T)
  have hn := isUnit_iff_ne_zero.mpr hT
  have hi : Function.Injective F := by
    intro X Y he
    change T⁻¹*(X*T)=T⁻¹*(Y*T) at he
    have hg := congrArg (fun M : Mat r => (T*M)*T⁻¹) he
    simpa only [mul_nonsing_inv_cancel_left _ _ hn,mul_assoc,mul_nonsing_inv _ hn,mul_one] using hg
  apply Scott.rank_le_of_kernel _ _ F hi
  intro X hx
  apply Scott.mem_kernel.mpr
  change (T⁻¹*A*T)*(T⁻¹*(X*T)) = (T⁻¹*(X*T))*(T⁻¹*A*T)
  simp only [mul_assoc,mul_nonsing_inv_cancel_left _ _ hn]
  rw [← mul_assoc A X,Scott.mem_kernel.mp hx,mul_assoc]

theorem codim_conjugate (A : Mat r) (hT : T.det ≠ 0) : codim (T⁻¹*A*T) = codim A := by
  have hn := isUnit_iff_ne_zero.mpr hT
  apply le_antisymm (codim_le_conjugate _ hT)
  have ht := codim_le_conjugate (T⁻¹*A*T) (T.isUnit_nonsing_inv_det hn).ne_zero
  simpa only [nonsing_inv_nonsing_inv _ hn,mul_assoc,mul_nonsing_inv_cancel_left _ _ hn,
    mul_nonsing_inv _ hn,mul_one] using ht

theorem Similar.codim_eq (h : Similar A B) : codim A = codim B := by
  obtain ⟨T,hT,he⟩ := h
  rw [← codim_conjugate B hT,mul_assoc,he,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hT)]

theorem codim_inv (hT : T.det ≠ 0) : codim T⁻¹ = codim T := by
  have hk (A : Mat r) (hA : A.det ≠ 0) : codim A⁻¹ ≤ codim A := by
    apply Scott.codim_mono
    intro X he
    have hg := congrArg (fun M : Mat r => A⁻¹*M*A⁻¹) he
    have hu := isUnit_iff_ne_zero.mpr hA
    simpa only [mul_assoc,nonsing_inv_mul_cancel_left _ _ hu,mul_nonsing_inv _ hu,mul_one] using hg.symm
  have hu := isUnit_iff_ne_zero.mpr hT
  have hl := hk T⁻¹ (T.isUnit_nonsing_inv_det hu).ne_zero
  rw [nonsing_inv_nonsing_inv _ hu] at hl
  exact le_antisymm (hk T hT) hl

theorem codim_log (D : Residue.Data T) : codim D.L = codim T := by
  refine le_antisymm (Scott.codim_mono fun _ he => D.intertwine D he) (Scott.codim_mono ?_)
  intro X h
  have he := (show Commute D.L X from h).exp_left
  rw [D.exp_L] at he
  exact he.eq

end
end ZilberPink.Fuchsian.Physical
