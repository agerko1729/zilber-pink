import ZilberPink.ACVControl
import ZilberPink.WeilDiskRank
import ZilberPink.DirichletDistanceNorm

/-!
# Controlling all Hodge projections by one metric trace
-/

namespace ZilberPink.Coordinates.DiskMetric

open Matrix Filter Set Energy.Dirichlet PuncturedLine FixedPart
open scoped Topology Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : ℂ → Mat r} {B : Mat r} {z : ℂ}

theorem trace_of_diagonal {F : Mat r} {U : ℝ} (h : ∀ i, (F i i).re ≤ U) : F.trace.re ≤ r*U := by
  change (∑ i, F i i).re ≤ _
  rw [Complex.re_sum]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

private theorem sq_unit (B : Mat r) (i : Fin r) :
    sq w a Q B (Pi.single i 1) = (weilForm w a Q B i i).re := by
  simp [sq,MetricCompact.quadratic]

theorem exists_diagonal_disk (w : ℤ) (a : Fin r → ℤ) :
    ∃ s : ℝ, 0 < s ∧ s < 1/2 ∧ ∀ (Q : Matrix (Fin r) (Fin r) ℚ) (H : ℂ → Mat r),
      (∀ z ∈ Metric.ball 0 1, HorizontalAt w a Q H z) → ∀ z, ‖z‖ ≤ s → ∀ i,
        (weilForm w a Q (H z) i i).re ≤ 5/4 * (weilForm w a Q (H 0) i i).re := by
  obtain ⟨L,hL,h⟩ := exists_disk_bound w a
  have hpos : 0 < L := by linarith
  let s := (2*L)⁻¹
  have hs : 0 < s := by positivity
  have he : L*s = 1/2 := by unfold s; field_simp
  refine ⟨s,hs,by nlinarith only [he,hL,hs],fun Q H hh z hz i => ?_⟩
  have hb : Controlled w a Q H s := h _ _ _ hs (fun z hz =>
    (Metric.isOpen_ball.eventually_mem (mem_ball_zero_iff.mpr (by linarith [he]))).mono (hh ·))
  simpa only [sq_unit] using hb z hz (Pi.single i 1) (by simp)

theorem exists_parts_bound (Q : Matrix (Fin r) (Fin r) ℚ) (i j : Fin r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : ℤ) (a : Fin r → ℤ) (B : Mat r) (p : ℤ),
      Polarized w a Q B → ‖parts a B p i j‖ ≤ C * (weilForm w a Q B).trace.re := by
  let u := dualVector Q i
  let v : Vec r := Pi.single j 1
  let C := max |Energy.Hermitian.qForm u 1| |Energy.Hermitian.qForm v 1|
  have hC : 0 ≤ C := (abs_nonneg _).trans (le_max_left _ _)
  refine ⟨C,hC,fun w a B p hB => ?_⟩
  let F := weilForm w a Q B
  have hF := TraceDistance.norm_le_trace (weil_posDef hB)
  have hb : 0 ≤ C*F.trace.re := mul_nonneg hC ((norm_nonneg _).trans hF)
  have ht (v : Vec r) (hv : |Energy.Hermitian.qForm v 1| ≤ C) : mass w a Q B v p ≤ C * F.trace.re := by
    have h := WeightEstimate.sq_parts hB v p
    rw [parts_apply,WeightEstimate.sq_piece hB (hodgeComponent_mem ..)] at h
    change mass w a Q B v p ≤ Energy.Hermitian.qForm v F at h
    have hd : |Energy.Hermitian.qForm v F| ≤ |Energy.Hermitian.qForm v 1| * ‖F‖ := by
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [mul_pow,sq_abs,sq_abs,TraceDistance.norm_sq,← Energy.Hermitian.frobeniusSq_trace,mul_comm]
      exact Energy.Hermitian.qForm_sq_le F v
    exact h.trans ((le_abs_self _).trans (hd.trans (mul_le_mul hv hF (norm_nonneg _) hC)))
  have hh := (entry_sq_le_mass hB v p i).trans (mul_le_mul (ht u (le_max_left _ _))
    (ht v (le_max_right _ _)) (mass_nonneg hB v p) hb)
  have hp : hodgeComponent a B v p i = parts a B p i j := by rw [← parts_apply]; simp [v]
  rw [hp,← pow_two] at hh
  exact (sq_le_sq₀ (norm_nonneg _) hb).mp hh

end
end ZilberPink.Coordinates.DiskMetric
