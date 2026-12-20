import ZilberPink.ClosedFamilyGaugeProjection

/-! The skew part of a real projection contracts a degenerate symmetric form with isotropic image. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

local notation "Qc" => Q.map (algebraMap ℚ ℂ)
local notation "cc" => starRingEnd ℂ

variable {S : Set (Mat r)} {B Y T : Mat r}

def PreservesForm (S : Set (Mat r)) (Q : Matrix (Fin r) (Fin r) ℚ) :=
  ∀ T ∈ S, Gauge ∅ Q T

private theorem adj_commute (hQ : (Qc).det ≠ 0) (hT : Gauge ∅ Q T)
    {M D : Mat r} (he : Qc * D = M.transpose * Qc) (hc : T*M=M*T) : T*D=D*T := by
  have h : T.transpose * M.transpose = M.transpose * T.transpose := by
    simpa only [transpose_mul] using congrArg Matrix.transpose hc.symm
  have hd : IsUnit (T.transpose * Qc).det := by
    rw [det_mul,det_transpose]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hT.basis hQ)
  have hh : (T.transpose * Qc) * (T * D) = (T.transpose * Qc) * (D * T) := by
    calc
      _ = Qc * D := by rw [←mul_assoc,hT.isometry]
      _ = M.transpose * (T.transpose * Qc * T) := by rw [hT.isometry,he]
      _ = T.transpose * (M.transpose * Qc) * T := by simp only [←mul_assoc,h]
      _ = _ := by rw [← he]; simp only [mul_assoc]
  simpa only [nonsing_inv_mul_cancel_left _ _ hd] using congrArg ((T.transpose * Qc)⁻¹ * ·) hh

theorem exists_contracting_direction (hB : Polarized w a Q B) (hs : HasProjections S)
    (hf : PreservesForm S Q) (hy : Y.map cc = Y) (ht : Y.transpose = Y)
    (he : Y * ((Qc).transpose⁻¹ * Y) = 0)
    (hk : ∀ T ∈ S, MapsTo T.mulVec Y.mulVecLin.ker Y.mulVecLin.ker) :
    ∃ X : Mat r, X.map cc = X ∧ X.transpose * Qc = -(Qc * X) ∧
      Y * X = (-2 : ℂ) • Y ∧ ∀ T ∈ S, T * X = X * T := by
  have hQ := form_invertible hB
  have hu := isUnit_iff_ne_zero.mpr hQ
  have hP : (Qc).transpose.det ≠ 0 := by rwa [det_transpose]
  have ht' : (Qc).transpose.map cc = (Qc).transpose := by ext i j; simp
  have hj : ((Qc).transpose⁻¹ * Y).map cc = (Qc).transpose⁻¹ * Y := by
    rw [Matrix.map_mul,EndHodge.map_inv cc hP,ht',hy]
  obtain ⟨M,hm,h₀,h₁,hc⟩ := real_projection hs (fun T hT => (hf T hT).real) hy hj he hk
  let D := (Qc)⁻¹ * M.transpose * Qc
  have hd : Qc * D = M.transpose * Qc := by
    rw [show D = (Qc)⁻¹ * (M.transpose * Qc) from mul_assoc ..,mul_nonsing_inv_cancel_left _ _ hu]
  have hd' : D.transpose * Qc = Qc * M := by
    have h := congrArg Matrix.transpose hd
    rw [transpose_mul (Qc) D,transpose_mul M.transpose (Qc),transpose_transpose,form_transpose hB,Matrix.mul_smul,Matrix.smul_mul] at h
    exact smul_right_injective _ (zpow_ne_zero _ (by norm_num : (-1:ℂ) ≠ 0)) h
  have hr : D.map cc = D := by
    have h : M.transpose.map cc = M.transpose := congrArg Matrix.transpose hm
    unfold D
    rw [Matrix.map_mul,Matrix.map_mul,EndHodge.map_inv cc hQ,form_real,h]
  have h₂ : Y * D = Y + Y := by
    have h := congrArg Matrix.transpose h₁
    simp only [transpose_mul,transpose_add,ht,transpose_nonsing_inv,transpose_transpose] at h
    unfold D
    rw [←mul_assoc,←mul_assoc,h,add_mul,nonsing_inv_mul_cancel_right _ _ hu]
  refine ⟨M-D,?_,?_,?_,fun T hT => ?_⟩
  · rw [Matrix.map_sub _ (map_sub _),hm,hr]
  · rw [transpose_sub,sub_mul,mul_sub,hd',hd,neg_sub]
  · rw [mul_sub,h₀,h₂,zero_sub,neg_smul,two_smul]
  · rw [mul_sub,sub_mul,hc T hT,adj_commute hQ (hf T hT) hd (hc T hT)]

end
end ZilberPink.Coordinates.ClosedFamily
