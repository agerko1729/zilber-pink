import ZilberPink.ClusterMahler
import ZilberPink.KummerBounds

/-!
# From the unit disk to coefficient bounds
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster

open Polynomial
noncomputable section
open scoped NumberField

open Real

theorem mahler_le {p : Polynomial ℂ} {A : ℝ} (hA : 1 ≤ A)
    (h : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖p.eval z‖ ≤ A) : p.mahlerMeasure ≤ A := by
  rcases eq_or_ne p 0 with rfl|hp
  · simpa using zero_le_one.trans hA
  have he : A = exp (circleAverage (fun _ => log A) 0 1) := by
    simp [circleAverage_def,mul_assoc,exp_log (zero_lt_one.trans_le hA)]
  rw [mahlerMeasure_def_of_ne_zero hp,he,circleAverage_def,smul_eq_mul]
  gcongr
  apply intervalIntegral.integral_mono_on (by positivity) p.intervalIntegrable_mahlerMeasure (by simp)
  intro x _
  rcases eq_or_ne (p.eval (circleMap 0 1 x)) 0 with h₀|h₀
  · simp [h₀,Real.log_nonneg hA]
  exact log_le_log (norm_pos_iff.mpr h₀) (h _ (by simp))

theorem coefficients {Q : Polynomial ℂ} {m N : ℕ} {A : ℝ}
    (hd : Q.natDegree = (m+2)*N) (hA : 1 ≤ A) (h₂ : (2:ℝ)^(m+2) ≤ A)
    (h : ∀ z, ‖z‖ ≤ 1 → ‖Q.eval z‖ ≤ (A^N)^14) : Bounds (A^N) 15 Q := by
  have hh := mahler_le (one_le_pow₀ (one_le_pow₀ hA)) h
  intro i
  have he : (Q.natDegree.choose i:ℝ) ≤ A^N := calc
    _ ≤ (2:ℝ)^Q.natDegree := by exact_mod_cast Nat.choose_le_two_pow Q.natDegree i
    _ ≤ _ := by rw [hd,pow_mul]; exact pow_le_pow_left₀ (by positivity) h₂ _
  rw [pow_succ' (A^N) 14]
  exact (Q.norm_coeff_le_choose_mul_mahlerMeasure i).trans
    (mul_le_mul he hh (mahlerMeasure_nonneg Q) (by positivity))

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster
