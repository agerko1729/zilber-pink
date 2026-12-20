import ZilberPink.ClosedFamilyGaugeMinimum

/-! A nonzero blow-up of nearly minimal Weil metrics is real, symmetric and isotropic, and minimizes its norm on the centralizer orbit. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

local notation "Qc" => Q.map (algebraMap ℚ ℂ)
local notation "cc" => starRingEnd ℂ

variable {α : Type} {l : Filter α} [l.NeBot] {H : α → Mat r} {Y : Mat r} {d : α → ℝ}

theorem real_symmetric_limit (hp : ∀ᶠ i in l, Polarized w a Q (H i))
    (ht : Tendsto (fun i => d i • weilForm w a Q (H i)) l (𝓝 Y)) :
    Y.map cc = Y ∧ Y.transpose=Y := by
  let W := fun i => d i • weilForm w a Q (H i)
  have hv (j k : Fin r) : Tendsto (fun i => W i j k) l (𝓝 (Y j k)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht j) k
  have hr : Y.map cc = Y := by
    ext j k
    apply Complex.conj_eq_iff_im.mpr
    have he : (fun i => (W i j k).im) =ᶠ[l] fun _ => 0 := by
      filter_upwards [hp] with i hi
      simp [W,weil_im_zero hi]
    exact tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp (hv j k)) (tendsto_const_nhds.congr' he.symm)
  refine ⟨hr,?_⟩
  ext j k
  have he : (fun i => W i k j) =ᶠ[l] fun i => W i j k := by
    filter_upwards [hp] with i hi
    have hh : star (weilForm w a Q (H i) k j) = weilForm w a Q (H i) j k :=
      (weil_posDef hi).isHermitian.apply j k
    rw [Complex.star_def,Complex.conj_eq_iff_im.mpr (weil_im_zero hi k j)] at hh
    exact congrArg (d i • ·) hh
  exact tendsto_nhds_unique ((hv k j).congr' he) (hv j k)

theorem isotropic_limit (hp : ∀ᶠ i in l, Polarized w a Q (H i)) (hz : Tendsto d l (𝓝 0))
    (ht : Tendsto (fun i => d i • weilForm w a Q (H i)) l (𝓝 Y)) :
    Y * ((Qc).transpose⁻¹ * Y) = 0 := by
  let P := (Qc).transpose⁻¹
  let W := fun i => d i • weilForm w a Q (H i)
  let D := (-1:ℂ)^w • (Qc).transpose
  have he : (fun i => W i * (P * W i)) =ᶠ[l] fun i => (d i * d i) • D := by
    filter_upwards [hp] with i hi
    have hv : weilForm w a Q (H i) * (P * weilForm w a Q (H i)) = D := by
      rw [show P * weilForm w a Q (H i) = _ from Tensor.torusOperator_of_weil hi,
        weilForm,mul_assoc,CuspSymmetry.weil_sq hi,Matrix.mul_smul,mul_one]
    simp only [W,Matrix.mul_smul,Matrix.smul_mul,smul_smul,hv]
  have hd : Tendsto (fun i => (d i * d i) • D) l (𝓝 0) := by
    simpa only [mul_zero,zero_smul] using (hz.mul hz).smul_const D
  exact tendsto_nhds_unique (ht.mul (ht.const_mul P)) (hd.congr' he.symm)

theorem minimum_limit {S : Set (Mat r)} {W : α → Mat r}
    (hm : ∀ᶠ i in l, WeakMinimum S Q (W i)) (hz : Tendsto d l (𝓝 0))
    (ht : Tendsto (fun i => d i • W i) l (𝓝 Y)) {T : Mat r} (hg : Gauge S Q T) :
    ‖Y‖ ≤ ‖T.transpose * Y * T‖ := by
  have hd : Tendsto (fun i => ‖T.transpose * (d i • W i) * T‖ + ‖d i‖) l (𝓝 ‖T.transpose * Y * T‖) := by
    simpa only [norm_zero,add_zero] using ((ht.const_mul T.transpose).mul_const T).norm.add hz.norm
  apply le_of_tendsto_of_tendsto ht.norm hd
  filter_upwards [hm] with i hi
  rw [Matrix.mul_smul,Matrix.smul_mul,norm_smul,norm_smul]
  simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left (hi T hg) (norm_nonneg (d i))

end
end ZilberPink.Coordinates.ClosedFamily
