import ZilberPink.Chow
import ZilberPink.ProjectiveHeight

/-!
# Normalizing an incidence polynomial

Division by one nonzero coefficient does not change the locus.
The height of each ratio is bounded by the projective coefficient
height. The indexing type is the finite support of the polynomial.
-/

namespace ZilberPink.Chow

open MvPolynomial

variable {I K : Type} [Field K]

/-- Homogeneous coordinates of a polynomial with zeros omitted. -/
noncomputable def coefficients (q : MvPolynomial I K) : ↥q.support → K :=
  fun e => q.coeff e.val

/-- Normalize by one coordinate in the support. -/
noncomputable def normalize (σ : K →+* ℂ) (q : MvPolynomial I K) (j : ↥q.support) :
    MvPolynomial I ℂ := C (σ (q.coeff j.val))⁻¹ * map σ q

theorem coeff_normalize (σ : K →+* ℂ) (q : MvPolynomial I K) (j : ↥q.support) (e : I →₀ ℕ) :
    (normalize σ q j).coeff e = σ (q.coeff e / q.coeff j.val) := by
  rw [normalize, coeff_C_mul, coeff_map, map_div₀, div_eq_mul_inv, mul_comm]

theorem degree_normalize (σ : K →+* ℂ) (q : MvPolynomial I K) (j : ↥q.support) :
    (normalize σ q j).totalDegree ≤ q.totalDegree := by
  classical
  unfold normalize
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem height_ratio [Height.AdmissibleAbsValues K]
    (q : MvPolynomial I K) (j : ↥q.support) (e : I →₀ ℕ) :
    Height.mulHeight₁ (q.coeff e / q.coeff j.val) ≤ Height.mulHeight (coefficients q) := by
  classical
  by_cases h : e ∈ q.support
  · exact ProjectiveHeight.mulHeight₁_div_le (coefficients q) ⟨e, h⟩ j
  · have he : q.coeff e = 0 := not_ne_iff.mp (mt mem_support_iff.mpr h)
    rw [he, zero_div, Height.mulHeight₁_zero]
    exact Height.one_le_mulHeight _

theorem decode_normalize {P : Type} (T : Presentation P) (i : ℕ) (σ : K →+* ℂ)
    (q : MvPolynomial (Fin i × Fin T.n) K) (j : ↥q.support) :
    decode T i (normalize σ q j) = decode T i (map σ q) := by
  have hn : σ (q.coeff j.val) ≠ 0 := by
    simpa using mem_support_iff.mp j.property
  ext x
  simp only [decode, Set.mem_setOf_eq, normalize, eval_mul, eval_C, mul_eq_zero, inv_eq_zero,
    hn, false_or]

end ZilberPink.Chow
