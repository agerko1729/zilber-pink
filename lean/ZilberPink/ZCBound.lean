import ZilberPink.ZCCompact
import ZilberPink.ZCEnd

/-!
# The rescaled nilpotent matrices are uniformly bounded
-/

namespace ZilberPink.Energy.Hermitian.Peripheral

open Matrix Set Metric
open scoped Matrix.Norms.Elementwise

variable {r : ℕ} {A : Mat r} (P : Peripheral A)

theorem sum_mass {s v : ℝ} {Q : Mat r} (hQ : pull Q (P.model s v) = 1) :
    (∑ k ∈ Finset.range P.n, P.mass v (P.B s k * Q)) = r := by
  rw [P.model_eq, map_sum] at hQ
  simp only [pull_mul] at hQ
  have h := congrArg (fun H : Mat r => H.trace.re) hQ
  simpa [mass, Matrix.trace_sum, Complex.re_sum] using h

theorem normalized_bounds : ∃ R : ℝ, 0 ≤ R ∧
    ∀ (s v : ℝ) (Q : Mat r), v ∈ Icc 0 1 → pull Q (P.model s v) = 1 →
      ∀ k ≤ P.n, ‖P.B s k * Q‖ ≤ R := by
  obtain ⟨c, hc, hh⟩ := P.mass_lower
  refine ⟨Real.sqrt (r / c), Real.sqrt_nonneg _, fun s v Q hv hq k hk => ?_⟩
  rcases hk.eq_or_lt with rfl | hk
  · rw [P.B_last, zero_mul, norm_zero]
    exact Real.sqrt_nonneg _
  have hb := Finset.single_le_sum (fun j _ => P.mass_nonneg hv (P.B s j * Q)) (Finset.mem_range.mpr hk)
  rw [P.sum_mass hq] at hb
  have hm := (hh _ hv _).trans hb
  have he : ‖P.B s k * Q‖ ^ 2 ≤ r / c := (le_div_iff₀ hc).mpr ((mul_comm ..).le.trans hm)
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt he

end ZilberPink.Energy.Hermitian.Peripheral
