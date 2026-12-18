import ZilberPink.BoundedLieBasis
import ZilberPink.FlagHeight

/-!
# Polynomial coefficient bounds from the detector alone

The constants are uniform in the group, the frame, the weight
labels and the filtered rank threshold. The hypothesis bounds
entries of the supplied integral detector in the given marking.
-/

namespace ZilberPink.Coordinates.Tensor

open MvPolynomial

/-- In bounded tensor formats the integral flag equations have
bounded cardinality and degree, and their coefficients grow at
most polynomially with the size of the detector. -/
theorem uniform_integral_flag_equations (r m k : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ {G : Set (Mat r)} (hG : RationalGroup G) (D : LineDetector G),
      D.m ≤ m → D.k ≤ k → ∀ H : ℝ, 0 ≤ H → (∀ s, ‖D.v s‖ ≤ H) →
      ∀ (w : ℤ) (a : Fin r → ℤ) (n : ℤ), ∃ E : Finset (MvPolynomial (Fin r × Fin r) ℤ),
        E.card ≤ flagEquationCount r m k ∧ (∀ p ∈ E, p.totalDegree ≤ flagEquationDegree r m k) ∧
        (∀ p ∈ E, ∀ e, ‖((p.coeff e : ℤ) : ℂ)‖ ≤ C * (1 + H) ^ N) ∧
        ∀ B : Mat r, B.det ≠ 0 →
          ((∀ s, weight w a s < 0 → (rho D.m D.k B⁻¹).mulVec D.v s = 0) ∧
            Filtered.rank (parabolicSpace a B) (lieSpace hG) ≤ n ↔
            ∀ p ∈ E, eval₂ (Int.castRingHom ℂ) (fun ij => B ij.1 ij.2) p = 0) := by
  obtain ⟨c, d, hc, hb⟩ := uniform_integral_lie_basis r m k
  let A := (rankFactor r : ℝ) * (1 + c) ^ (r * r)
  let C := 1 + max (tensorFactor r m k : ℝ) A
  let N := d * (r * r) + 1
  have hC : 0 < C := by unfold C; positivity
  have htc : (tensorFactor r m k : ℝ) ≤ C := (le_max_left _ _).trans (le_add_of_nonneg_left zero_le_one)
  have hac : A ≤ C := (le_max_right _ _).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨C, N, hC, fun {G} hG D hm hk H hH hv w a n => ?_⟩
  obtain ⟨l, hl, T, _, hs, hT⟩ := hb hG D hm hk H hH hv
  let L := (1 + c) * (1 + H) ^ d
  have hu : 1 ≤ 1 + H := le_add_of_nonneg_right hH
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hc.le) (one_le_pow₀ hu)
  have hh : c * (1 + H) ^ d ≤ L :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  obtain ⟨E, hn, hd, he, hi⟩ := D.flag_equations_of_height hG w a n hm hk hH hv hl hs
    (fun i j t => (hT i j t).trans hh) hL
  refine ⟨E, hn, hd, fun p hp e => ((he p hp).coeff e).trans (max_le ?_ ?_), hi⟩
  · have ht : H ≤ (1 + H) ^ N := by
      calc
        H ≤ (1 + H) ^ 1 := by rw [pow_one]; exact le_add_of_nonneg_left zero_le_one
        _ ≤ _ := pow_le_pow_right₀ hu (by unfold N; omega)
    exact mul_le_mul htc ht hH hC.le
  · calc
      _ = A * (1 + H) ^ (d * (r * r)) := by simp only [L, A, mul_pow, pow_mul, mul_assoc]
      _ ≤ _ := mul_le_mul hac (pow_le_pow_right₀ hu (Nat.le_add_right _ _)) (by positivity) hC.le

end ZilberPink.Coordinates.Tensor
