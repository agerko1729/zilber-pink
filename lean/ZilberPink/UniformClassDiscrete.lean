import ZilberPink.ADAEstimates
import ZilberPink.IntegralSpan

/-! # Quantization of the pairing on integral vectors -/

namespace ZilberPink.Coordinates.UniformClass

open Matrix WeightDescent
variable {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℚ)

theorem denominator : ∃ c : ℂ, c ≠ 0 ∧ ∀ u v : Vec r, Integral u → Integral v →
    ∃ n : ℤ, (n:ℂ) = c * pairing Q u v := by
  obtain ⟨c,hc,he⟩ := FixedSpan.clear (v := Q.map (algebraMap ℚ ℂ)) (fun i j => ⟨Q i j,rfl⟩)
  choose M hM using he
  refine ⟨c,hc,fun u v hu hv => ?_⟩
  choose x hx using hu
  choose y hy using hv
  refine ⟨∑ i, ∑ j, M i j * x i * y j,?_⟩
  simp only [pairing,Finset.mul_sum,Int.cast_sum,Int.cast_mul,hM,hx,hy,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,mul_assoc]
  rfl

/-- Discreteness upgrades a bound on the squared absolute value to a bound of the same order on the absolute value itself. -/
theorem linear_of_square : ∃ M : ℝ, 0 < M ∧ ∀ u v : Vec r, Integral u → Integral v →
    ‖pairing Q u v‖ ≤ M * ‖pairing Q u v‖^2 := by
  obtain ⟨c,hc,hd⟩ := denominator Q
  refine ⟨‖c‖,norm_pos_iff.mpr hc,fun u v hu hv => ?_⟩
  by_cases he : pairing Q u v = 0
  · simp [he]
  obtain ⟨n,hn⟩ := hd u v hu hv
  have hh : 1 ≤ ‖c‖ * ‖pairing Q u v‖ := by
    rw [← norm_mul,← hn,Complex.norm_intCast]
    have hw : n ≠ 0 := fun h => mul_ne_zero hc he (by simpa only [h,Int.cast_zero] using hn.symm)
    have hz : 1 ≤ |n| := by have ht := abs_pos.mpr hw; omega
    exact_mod_cast hz
  simpa only [one_mul,pow_two,mul_assoc] using mul_le_mul_of_nonneg_right hh (norm_nonneg (pairing Q u v))

end ZilberPink.Coordinates.UniformClass
