import ZilberPink.ClosedFamilyGaugeMinimum
import ZilberPink.ABNGram

/-! Limits of rescaled metrics have kernel invariant under each bounded operator. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

local notation "Qc" => Q.map (algebraMap ℚ ℂ)
local notation "cc" => starRingEnd ℂ

variable {α : Type} {l : Filter α} {H : α → Mat r} {Y T : Mat r} {d : α → ℝ}

theorem Bound.complex (h : Bound l w a Q H T) (hp : ∀ᶠ i in l, Polarized w a Q (H i)) :
    ∃ C : ℝ, ∀ᶠ i in l, ∀ v, sq w a Q (H i) (T.mulVec v) ≤ C * sq w a Q (H i) v := by
  obtain ⟨C,_,h⟩ := h
  refine ⟨2*C,?_⟩
  filter_upwards [h,hp] with i hi hB v
  let u : Vec r := fun j => (v j).re
  let z : Vec r := fun j => (v j).im
  have he : v = u + Complex.I • z := by
    ext j
    simpa [u,z,mul_comm] using (Complex.re_add_im (v j)).symm
  have hq := WeightEstimate.sq_sum hB (T.mulVec u) (Complex.I • T.mulVec z)
  rw [WeightEstimate.sq_smul,Complex.norm_I,one_pow,one_mul,← mulVec_smul,←mulVec_add,←he] at hq
  have hu := hi u (by ext j; simp [u])
  have hz := hi z (by ext j; simp [z])
  rw [sq_re_im hB v]
  exact hq.trans (by change _ ≤ 2*C*(sq w a Q (H i) u + sq w a Q (H i) z); linarith)

private theorem quadratic_scale (A : Mat r) (v : Vec r) (c : ℝ) :
    MetricCompact.quadratic (c • A) v = c * MetricCompact.quadratic A v := by
  simp [MetricCompact.quadratic,smul_mulVec,dotProduct_smul]

theorem Bound.limit_kernel [l.NeBot] (h : Bound l w a Q H T) (hp : ∀ᶠ i in l, Polarized w a Q (H i))
    (hd : ∀ᶠ i in l, 0 ≤ d i) (ht : Tendsto (fun i => d i • weilForm w a Q (H i)) l (𝓝 Y)) :
    MapsTo T.mulVec Y.mulVecLin.ker Y.mulVecLin.ker := by
  obtain ⟨C,hC⟩ := h.complex hp
  intro v hv
  change Y.mulVec v = 0 at hv
  change Y.mulVec (T.mulVec v) = 0
  ext j
  let f := fun A : Mat r => ‖A.mulVec (T.mulVec v) j‖^2
  let g := fun A : Mat r => (A j j).re * (C * MetricCompact.quadratic A v)
  have hf : Continuous f :=
    ((continuous_apply j).comp (continuous_id.matrix_mulVec continuous_const)).norm.pow _
  have hg : Continuous g :=
    (Complex.continuous_re.comp ((continuous_apply j).comp (continuous_apply j))).mul
      (continuous_const.mul (Complex.continuous_re.comp (continuous_const.dotProduct
        (continuous_id.matrix_mulVec continuous_const))))
  have hx : f Y ≤ g Y := by
    apply le_of_tendsto_of_tendsto ((hf.tendsto Y).comp ht) ((hg.tendsto Y).comp ht)
    filter_upwards [hp,hd,hC] with i hi hd hC
    let A := d i • weilForm w a Q (H i)
    have ha : A.PosSemidef := (weil_posDef hi).posSemidef.smul hd
    have hb : MetricCompact.quadratic A (T.mulVec v) ≤ C * MetricCompact.quadratic A v := by
      unfold A
      rw [quadratic_scale,quadratic_scale,mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (hC v) hd
    exact (Tensor.coordinate_gram ha _ _).trans (mul_le_mul_of_nonneg_left hb ha.diag_nonneg.1)
  simpa [g,MetricCompact.quadratic,hv,f] using hx

end
end ZilberPink.Coordinates.ClosedFamily
