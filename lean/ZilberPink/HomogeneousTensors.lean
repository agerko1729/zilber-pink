import ZilberPink.FlagOrbitDerivative

/-!
# Total weight of a detecting tensor

A scalar in the real torus acts by the unpadded degree times
the weight. A line stable under the torus therefore has a single
total weight. In weight zero this imposes no condition on the
unpadded degree.
-/

namespace ZilberPink.Coordinates.Tensor

variable {r m k : ℕ} {B : Mat r} {w : ℤ} {a : Fin r → ℤ} {v : Word r m k → ℂ}

/-- All nonzero entries have the indicated total weight. -/
def HomogeneousWeight (w p : ℤ) (v : Word r m k → ℂ) : Prop :=
  ∀ s, v s ≠ 0 → w * degree s = p

private theorem rho_real_torus (w : ℤ) (a : Fin r → ℤ) (hB : B.det ≠ 0)
    (x : ℝ) (hx : x ≠ 0) (v : Word r m k → ℂ) (s : Word r m k) :
    (rho m k (torusOperator w a B x)).mulVec v s = (x : ℂ) ^ (w * degree s) * v s := by
  rw [torusOperator_real w a B hB x hx, rho_scalar, Matrix.mulVec_diagonal, zpow_mul,
    zpow_natCast]

theorem LineDetector.exists_homogeneousWeight {G : Set (Mat r)} (D : LineDetector G)
    (hB : B.det ≠ 0) (hT : hodgeTorus w a B ⊆ G) :
    ∃ p : ℤ, HomogeneousWeight w p D.v := by
  obtain ⟨s, hs⟩ : ∃ s, D.v s ≠ 0 := by
    by_contra! he
    exact D.ne (funext he)
  obtain ⟨_, c, _, hc⟩ := (D.detects _).mp (hT (torusOperator_mem w a B hB
    (z := ((2 : ℝ) : ℂ)) (by norm_num)))
  have he (t : Word r D.m D.k) (ht : D.v t ≠ 0) : ((2 : ℝ) : ℂ) ^ (w * degree t) = c := by
    apply mul_right_cancel₀ ht
    rw [← rho_real_torus w a hB 2 (by norm_num), hc]
    rfl
  refine ⟨w * degree s, fun t ht => ?_⟩
  have heq := (he t ht).trans (he s hs).symm
  apply zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
  exact_mod_cast heq

/-- On vectors of the same total weight and circle weight zero
the entire torus acts by a common nonzero scalar. -/
theorem Balanced.torus_eigen (hv : Balanced w a B v) (hB : B.det ≠ 0)
    {p : ℤ} (hp : HomogeneousWeight w p v) {z : ℂ} (hz : z ≠ 0) :
    (rho m k (torusOperator w a B z)).mulVec v = (‖z‖ : ℂ) ^ p • v := by
  have hn := norm_ne_zero_iff.mpr hz
  have hc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hn
  let t := z / (‖z‖ : ℂ)
  have ht : ‖t‖ = 1 := by simp [t, hn]
  have he := (unit_circle_fixed_iff w a hB v).mpr hv t ht
  have hg : torusOperator w a B z = torusOperator w a B ‖z‖ * torusOperator w a B t := by
    rw [← torusOperator_mul w a B hB, mul_comm, show t * (‖z‖ : ℂ) = z from div_mul_cancel₀ _ hc]
  rw [hg, rho_mul, ← Matrix.mulVec_mulVec, he]
  funext s
  rw [rho_real_torus w a hB _ hn, Pi.smul_apply, smul_eq_mul]
  by_cases h : v s = 0
  · simp [h]
  · rw [hp s h]

end ZilberPink.Coordinates.Tensor
