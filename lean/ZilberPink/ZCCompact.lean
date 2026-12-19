import ZilberPink.ZCModel

/-!
# Uniform coercivity of the angular forms
-/

namespace ZilberPink.Energy.Hermitian.Peripheral

open Matrix Set Metric
open scoped Matrix.Norms.Elementwise ComplexOrder

variable {r : ℕ} {A : Mat r} (P : Peripheral A)

noncomputable def mass (v : ℝ) (Q : Mat r) := (pull Q (P.angular v)).trace.re

theorem mass_scale (v s : ℝ) (Q : Mat r) : P.mass v (s • Q) = s ^ 2 * P.mass v Q := by
  simp [mass, pull_apply, conjTranspose_smul, pow_two, mul_assoc]

theorem mass_continuous : Continuous (fun x : ℝ × Mat r => P.mass x.1 x.2) := by
  unfold mass angular
  simp only [pull_apply]
  fun_prop

theorem mass_pos {v : ℝ} (hv : v ∈ Icc 0 1) {Q : Mat r} (hQ : Q ≠ 0) : 0 < P.mass v Q := by
  obtain ⟨B, hb, he⟩ := exists_gram (P.pos_angular hv)
  have h : B * Q ≠ 0 := fun h => hQ (by
    rw [← one_mul Q, ← nonsing_inv_mul B hb, mul_assoc, h, mul_zero])
  rw [mass, he, pull_gram, Matrix.trace_mul_comm, ← frobeniusSq_trace]
  have hex : ∃ i j, (B * Q) i j ≠ 0 := by
    by_contra! hh
    exact h (Matrix.ext hh)
  obtain ⟨i, j, hij⟩ := hex
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨(i, j), Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hij)⟩

theorem mass_nonneg {v : ℝ} (hv : v ∈ Icc 0 1) (Q : Mat r) : 0 ≤ P.mass v Q := by
  rcases eq_or_ne Q 0 with rfl | h
  · simp [mass, pull_apply]
  exact (P.mass_pos hv h).le

theorem mass_lower : ∃ c : ℝ, 0 < c ∧ ∀ v ∈ Icc 0 1, ∀ Q, c * ‖Q‖ ^ 2 ≤ P.mass v Q := by
  let U := Icc (0 : ℝ) 1 ×ˢ sphere (0 : Mat r) 1
  have hu : IsCompact U := isCompact_Icc.prod (isCompact_sphere _ _)
  have hp : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ U, c ≤ P.mass y.1 y.2 := by
    by_cases he : U.Nonempty
    · obtain ⟨y, hy, h⟩ := hu.exists_isMinOn he P.mass_continuous.continuousOn
      have hnorm : ‖y.2‖ = 1 := mem_sphere_zero_iff_norm.mp hy.2
      exact ⟨_, P.mass_pos hy.1 (norm_pos_iff.mp (hnorm.symm ▸ zero_lt_one)), h⟩
    exact ⟨1, zero_lt_one, fun y hy => (he ⟨y, hy⟩).elim⟩
  obtain ⟨c, hc, hh⟩ := hp
  refine ⟨c, hc, fun v hv Q => ?_⟩
  rcases eq_or_ne Q 0 with rfl | h
  · simp [mass, pull_apply]
  have hn := norm_pos_iff.mpr h
  have hm : (v, ‖Q‖⁻¹ • Q) ∈ U := by
    refine ⟨hv, mem_sphere_zero_iff_norm.mpr ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have hb := hh _ hm
  change c ≤ P.mass v (‖Q‖⁻¹ • Q) at hb
  rwa [mass_scale, inv_pow, le_inv_mul_iff₀ (sq_pos_of_pos hn), mul_comm] at hb

end ZilberPink.Energy.Hermitian.Peripheral
