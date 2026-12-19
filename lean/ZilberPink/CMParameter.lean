import ZilberPink.CMPrincipal
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Period one constrains the possible fractional pole orders
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace CM

variable {q f g : ℂ → ℂ} {n m : ℕ} {a b : ℂ}

def Q (N : ℕ) (z : ℂ) : ℂ := Complex.exp ((Real.pi / N : ℝ) * Complex.I * z)

theorem Q_ne (N : ℕ) (z : ℂ) : Q N z ≠ 0 := Complex.exp_ne_zero _

theorem Q_shift (N : ℕ) (z : ℂ) : Q N (z+1) = Q N 1 * Q N z := by
  unfold Q
  rw [← Complex.exp_add]
  congr 1
  ring

variable {N : ℕ}

theorem Q_limit (hN : 0 < N) : Tendsto (Q N) cusp (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := im_cusp.const_mul_atTop_of_neg (neg_lt_zero.mpr (show 0 < Real.pi / N by positivity))
  refine (Real.tendsto_exp_atBot.comp ht).congr' (.of_forall fun z => ?_)
  simp [Q,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem Q_root (hN : 0 < N) : IsPrimitiveRoot (Q N 1) (2*N) := by
  have he : Q N 1 = Complex.exp (2 * Real.pi * Complex.I / (↑(2*N) : ℂ)) := by
    unfold Q
    congr 1
    push_cast
    ring
  rw [he]
  exact Complex.isPrimitiveRoot_exp _ (by omega)

theorem root_integral {x : ℂ} (hn : 0 < n) (he : x^n = 1) : x ∈ O := by
  have ht : IsIntegral ℤ (x^n) := by rw [he]; exact isIntegral_one
  exact ht.of_pow hn

theorem Q_orders (hN : 0 < N) (h : Modular f) (ht : Term (Q N) n f a) (ha : a ≠ 0) : 2*N ∣ n := by
  have hs : Tendsto (fun z : ℂ => z+1) cusp cusp := tendsto_comap_iff.mpr (by
    simpa [Function.comp_def] using im_cusp)
  have he : (fun z => Q N 1 ^ n * cleared (Q N) n f z) =ᶠ[cusp]
      cleared (Q N) n f ∘ (fun z => z+1) := by
    filter_upwards [cusp_pos] with z hz
    simp only [Function.comp_apply,cleared,Q_shift,mul_pow,h.shift z hz,mul_assoc]
  have hh := tendsto_nhds_unique ((ht.limit.const_mul (Q N 1 ^ n)).congr' he) (ht.limit.comp hs)
  apply (Q_root hN).dvd_of_pow_eq_one
  exact mul_right_cancel₀ ha (hh.trans (one_mul a).symm)

end CM
end
end ZilberPink.Legendre
