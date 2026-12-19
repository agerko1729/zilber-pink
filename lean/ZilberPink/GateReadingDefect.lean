import ZilberPink.GateReadingDistance

/-!
# A reference lower bound at a fixed leading discrepancy
-/

namespace ZilberPink.Entropy

open Function Set Filter
open scoped Topology
noncomputable section

open Trace Rectangle
variable {X D : Type} [PseudoMetricSpace X] [Fintype D] [DecidableEq D] {t s : ℕ}
    {e : D} (A : DigitReadings D X t s e)

/-- Correct the integral coefficient on both real copies. The cost
    depends only on c and is independent of the matrix and both widths. -/
theorem DigitReadings.corrected_lower (w : D → Label t s) {c u : ℤ}
    (he : w e = (c : Label t s) + 2^t * (u : Label t s)) (hu : Odd u) (hst : s ≤ t) :
    2 * s * Real.log 2 ≤ (dist (A.full (.refl _)) (A.full (shear w)) +
      2 * Real.sqrt (2 * Real.log (c.natAbs + 1 : ℕ)))^2 := by
  let v := Function.update w e (2^t * (u : Label t s))
  have hv : v e = 2^t * (u : Label t s) := by simp [v]
  have hh : w e = v e + c := by rw [hv,he,add_comm]
  have hh' : v e = w e + ((-c : ℤ) : Label t s) := by rw [hh,Int.cast_neg]; ring
  have ho : ∀ i ≠ e, w i = v i := by intro i hi; simp [v,hi]
  have hp := Real.sqrt_le_sqrt (shear_ambiguity v w e c hh ho)
  have hq := Real.sqrt_le_sqrt (shear_ambiguity w v e (-c) hh' (fun i hi => (ho i hi).symm))
  rw [Int.natAbs_neg] at hq
  have hshift := A.ambiguity w v
  have ht := dist_triangle (A.full (.refl _)) (A.full (shear w)) (A.full (shear v))
  refine (A.lower v hv hu hst).trans (pow_le_pow_left₀ dist_nonneg ?_ 2)
  linarith only [hp,hq,hshift,ht]

/-- A fixed ratio above one suffices in the trace obstruction. -/
theorem DigitReadings.linear_lower (w : D → Label t s) {c u : ℤ}
    (he : w e = (c : Label t s) + 2^t * (u : Label t s)) (hu : Odd u) (hst : s ≤ t) :
    (3/2 : ℝ) * s * Real.log 2 ≤ dist (A.full (.refl _)) (A.full (shear w))^2 +
      24 * Real.log (c.natAbs + 1 : ℕ) := by
  have h := A.corrected_lower w he hu hst
  let C := Real.log (c.natAbs + 1 : ℕ)
  have hC : 0 ≤ C := Real.log_nonneg (by exact_mod_cast (show 1 ≤ c.natAbs+1 by omega))
  have hc := Real.sq_sqrt (by linarith only [hC] : 0 ≤ 2*C)
  change 2*s*Real.log 2 ≤ (dist (A.full (.refl _)) (A.full (shear w)) + 2*Real.sqrt (2*C))^2 at h
  change (3/2:ℝ)*s*Real.log 2 ≤ dist (A.full (.refl _)) (A.full (shear w))^2 + 24*C
  nlinarith only [h,hc,sq_nonneg (dist (A.full (.refl _)) (A.full (shear w)) - 6*Real.sqrt (2*C))]

end
end ZilberPink.Entropy
