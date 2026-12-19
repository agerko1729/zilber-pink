import ZilberPink.YHSpectrum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Matrix powers of polynomial growth have spectral radius at most one
-/

namespace ZilberPink.Energy.Hermitian

open Filter Matrix
open scoped Topology

variable {r : ℕ} {A : Mat r}

def PolynomialGrowth (A : Mat r) : Prop :=
  ∀ i j, ∃ (C : ℝ) (N : ℕ), ∀ n : ℕ, ‖(A ^ n) i j‖ ≤ C * (1 + (n : ℝ)) ^ N

theorem PolynomialGrowth.decay (h : PolynomialGrowth A) {x : ℂ} (hx : 1 < ‖x‖) (i j : Fin r) :
    Tendsto (fun n : ℕ => (A ^ n) i j / x ^ n) atTop (𝓝 0) := by
  obtain ⟨C, N, hh⟩ := h i j
  have hc : 0 ≤ C := by simpa using (norm_nonneg _).trans (hh 0)
  have ht : Tendsto (fun n : ℕ => C * 2 ^ N * ((n : ℝ) ^ N / ‖x‖ ^ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_const_div_const_pow_of_one_lt N hx).const_mul (C * 2 ^ N)
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [norm_div, norm_pow, ← mul_div_assoc, mul_assoc, ← mul_pow]
  refine div_le_div_of_nonneg_right ((hh n).trans ?_) (pow_nonneg (norm_nonneg _) _)
  gcongr
  linarith

theorem PolynomialGrowth.root_le_one (h : PolynomialGrowth A) {x : ℂ} (hx : A.charpoly.IsRoot x) :
    ‖x‖ ≤ 1 := by
  by_contra! hu
  have hn : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hu)
  have he : Module.End.HasEigenvalue A.mulVecLin x := by
    rwa [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin]
  obtain ⟨v, hv⟩ := he.exists_hasEigenvector
  have heq : A.mulVec v = x • v := hv.apply_eq_smul
  have hp (n : ℕ) : (A ^ n).mulVec v = x ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, heq, smul_smul, pow_succ]
  apply hv.2
  funext i
  have hh (n : ℕ) : (∑ j, ((A ^ n) i j / x ^ n) * v j) = v i := by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    change (A ^ n).mulVec v i / x ^ n = _
    rw [hp, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero n hn)]
  have ht (j : Fin r) : Tendsto (fun n => (A ^ n) i j / x ^ n * v j) atTop (𝓝 0) := by
    simpa only [zero_mul] using (h.decay hu i j).mul_const (v j)
  have hh' := tendsto_finsetSum Finset.univ (fun j _ => ht j)
  simp only [hh, Finset.sum_const_zero] at hh'
  exact tendsto_nhds_unique tendsto_const_nhds hh'

end ZilberPink.Energy.Hermitian
