import ZilberPink.ClosedFamilyGaugeDirection

/-! An element of the real centralizer reduces the norm of any nonzero limiting isotropic metric. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

local notation "Qc" => Q.map (algebraMap ℚ ℂ)
local notation "cc" => starRingEnd ℂ

variable {S : Set (Mat r)} {B Y X T : Mat r}

private def move (X : Mat r) (u : ℝ) := (1 : Mat r) + u • X

private theorem move_real (h : X.map cc=X) (u : ℝ) : (move X u).map cc = move X u := by
  ext i j
  have h' := congrFun (congrFun h i) j
  simp only [Matrix.map_apply] at h'
  simp [move, Matrix.one_apply,apply_ite,h']

private theorem move_commute (h : T*X=X*T) (u : ℝ) : T*move X u=move X u*T := by
  simp only [move,mul_add,add_mul,mul_one,one_mul,Matrix.mul_smul,Matrix.smul_mul,h]

private theorem move_form (h : X.transpose * Qc = -(Qc * X)) (u : ℝ) :
    (move X u).transpose * Qc * move X u = Qc + u^2 • (X.transpose * Qc * X) := by
  simp only [move,transpose_add,transpose_one,transpose_smul,mul_add,add_mul,one_mul,mul_one,
    Matrix.smul_mul,Matrix.mul_smul,neg_mul,smul_smul,pow_two,h,smul_neg]
  abel

private theorem move_metric (h : Y*X=(-2 : ℂ) • Y) (u : ℝ) : Y * move X u = (1-2*u) • Y := by
  have hh : Y*X=(-2 : ℝ) • Y := by simpa only [neg_smul,two_smul] using h
  rw [move,mul_add,mul_one,Matrix.mul_smul,hh,smul_smul,show 1-2*u = 1+u*(-2) by ring,add_smul,one_smul]

private theorem cayley_gauge (hr : X.map cc=X) (hq : X.transpose * Qc = -(Qc * X))
    (hc : ∀ T ∈ S, T*X=X*T) {u : ℝ} (hu : (move X u).det ≠ 0) (hv : (move X (-u)).det ≠ 0) :
    Gauge S Q (move X u * (move X (-u))⁻¹) := by
  let A := move X u
  let C := move X (-u)
  have h := isUnit_iff_ne_zero.mpr hv
  have he : A.transpose * Qc * A = C.transpose * Qc * C := by
    rw [show A=move X u from rfl,show C=move X (-u) from rfl,move_form hq,move_form hq,neg_sq]
  refine ⟨by rw [det_mul]; exact mul_ne_zero hu (isUnit_nonsing_inv_det _ h).ne_zero,
    by rw [Matrix.map_mul,EndHodge.map_inv cc hv,move_real hr,move_real hr],?_,?_⟩
  · change (A*C⁻¹).transpose * Qc * (A*C⁻¹) = _
    calc
      _ = (C⁻¹).transpose * (A.transpose * Qc * A) * C⁻¹ := by simp only [transpose_mul,mul_assoc]
      _ = _ := by
        rw [he,←mul_assoc,←mul_assoc,←transpose_mul,mul_nonsing_inv C h,transpose_one,one_mul,
          mul_nonsing_inv_cancel_right _ _ h]
  intro T hT
  rw [←mul_assoc,move_commute (hc T hT),mul_assoc,commute_inv hv (move_commute (hc T hT) (-u)),←mul_assoc]

theorem exists_contracting_gauge (hB : Polarized w a Q B) (hs : HasProjections S)
    (hf : PreservesForm S Q) (hy : Y.map cc = Y) (ht : Y.transpose = Y)
    (he : Y * ((Qc).transpose⁻¹ * Y) = 0)
    (hk : ∀ T ∈ S, MapsTo T.mulVec Y.mulVecLin.ker Y.mulVecLin.ker) (hn : Y ≠ 0) :
    ∃ T, Gauge S Q T ∧ ‖T.transpose * Y * T‖ < ‖Y‖ := by
  obtain ⟨X,hr,hq,hm,hc⟩ := exists_contracting_direction hB hs hf hy ht he hk
  have ha : Continuous (move X) := continuous_const.add (continuous_id.smul continuous_const)
  have h₁ : ∀ᶠ u in 𝓝 (0:ℝ), (move X u).det ≠ 0 :=
    ha.matrix_det.continuousAt.eventually_ne (by simp [move])
  have h₂ : ∀ᶠ u in 𝓝 (0:ℝ), (move X (-u)).det ≠ 0 :=
    (ha.comp continuous_neg).matrix_det.continuousAt.eventually_ne (by simp [move])
  have h₃ : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u ∧ u < 1/2 ∧ (move X u).det ≠ 0 ∧ (move X (-u)).det ≠ 0 :=
    (show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u from self_mem_nhdsWithin).and (((eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).and (h₁.and h₂)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨u,h₀,hv,hA,hC⟩ := h₃.exists
  let T := move X u * (move X (-u))⁻¹
  let d := (1-2*u)/(1+2*u)
  have hp : 0 < 1+2*u := by linarith
  have hd : 0 < d := div_pos (by linarith) hp
  have hd' : d < 1 := (div_lt_one hp).mpr (by linarith)
  have he : Y * move X u = (d • Y) * move X (-u) := by
    rw [Matrix.smul_mul,move_metric hm,move_metric hm,smul_smul,show 1-2*(-u) = 1+2*u by ring,
      show d*(1+2*u)=1-2*u from div_mul_cancel₀ _ hp.ne']
  have hm : Y*T=d • Y := by
    rw [show T = _ * _ from rfl,←mul_assoc,he,mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr hC)]
  have hm' : T.transpose*Y=d • Y := by
    simpa only [transpose_mul,transpose_smul,ht] using congrArg Matrix.transpose hm
  refine ⟨T,cayley_gauge hr hq hc hA hC,?_⟩
  rw [hm',Matrix.smul_mul,hm,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
  have h := norm_pos_iff.mpr hn
  exact (mul_lt_of_lt_one_left (mul_pos hd h) hd').trans (mul_lt_of_lt_one_left h hd')

end
end ZilberPink.Coordinates.ClosedFamily
