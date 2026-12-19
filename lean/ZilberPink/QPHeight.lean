import ZilberPink.QPTests
import ZilberPink.ProjectiveHeight

/-!
# Affine separation with joint logarithmic height

The affine coefficient tuple begins with 1, so the bound controls
the scale of the polynomial. We use natural logarithms and divide
Mathlib's tuple height by the degree of the coefficient field.
-/

namespace ZilberPink.Separation

open Filter MvPolynomial

variable {d : ℕ} {y : Fin d → ℂ} {K : Type} [Field K]

noncomputable def affineTuple (p : MvPolynomial (Fin d) K) : Option ↥p.support → K
  | none => 1
  | some i => p.coeff i.val

private theorem mem_tests [NumberField K] (σ : K →+* ℂ) (p : MvPolynomial (Fin d) K)
    {k : ℕ} (hd : p.totalDegree ≤ k) (hK : Module.finrank ℚ K ≤ k)
    (hh : Height.logHeight (affineTuple p) ≤ (k : ℝ) * Module.finrank ℚ K) :
    p.map σ ∈ Precision.tests (Fin d) (2*k) := by
  refine ⟨K, inferInstance, inferInstance, σ, p, by omega, by omega, fun i => ?_, rfl⟩
  have h₁ : Height.logHeight₁ (p.coeff i) ≤ (k : ℝ) * Module.finrank ℚ K := by
    by_cases hi : i ∈ p.support
    · have he := ProjectiveHeight.logHeight₁_div_le (affineTuple p) (some ⟨i,hi⟩) none
      simpa only [affineTuple, div_one] using he.trans hh
    · rw [notMem_support_iff.mp hi, Height.logHeight₁_zero]
      positivity
  apply h₁.trans
  have ht : 1 ≤ 2 * Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h₂ := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ k * Module.finrank ℚ K)
  push_cast
  nlinarith only [h₂]

/-- The threshold for the simultaneous separation bound is independent
of the coefficient field and its chosen embedding. -/
theorem Separated.joint_logHeight (hy : Separated y) :
    ∀ᶠ k : ℕ in atTop, ∀ (L : Type) (_ : Field L) (_ : NumberField L)
      (σ : L →+* ℂ) (p : MvPolynomial (Fin d) L), p ≠ 0 → p.totalDegree ≤ k →
      Module.finrank ℚ L ≤ k →
      Height.logHeight (affineTuple p) ≤ (k : ℝ) * Module.finrank ℚ L →
      Real.exp (-((k : ℝ) ^ (exponent d + 1))) ≤ ‖eval₂ σ y p‖ := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp hy.tests
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop (2^exponent d)]
    with k hk hlarge L hL hNF σ p hn hd hdeg hht
  letI := hL
  letI := hNF
  have ht := mem_tests σ p hd hdeg hht
  have hp : p.map σ ≠ 0 := fun h => hn ((map_injective σ σ.injective) (h.trans (map_zero _).symm))
  rw [eval₂_eq_eval_map]
  refine le_trans ?_ (ha (2*k) (by omega) _ ht hp)
  rw [Real.exp_le_exp, neg_le_neg_iff, Nat.cast_mul, Nat.cast_ofNat, mul_pow, pow_succ']
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlarge) (by positivity)

/-- Joint affine height tests at the natural-logarithm scale. -/
def affineTests (d k : ℕ) : Set (MvPolynomial (Fin d) ℂ) :=
  {p | ∃ (L : Type) (_ : Field L) (_ : NumberField L) (σ : L →+* ℂ)
    (q : MvPolynomial (Fin d) L), q.totalDegree ≤ k ∧ Module.finrank ℚ L ≤ k ∧
    Height.logHeight (affineTuple q) ≤ (k : ℝ) * Module.finrank ℚ L ∧ p = q.map σ}

theorem affineTests_subset (d k : ℕ) : affineTests d k ⊆ Precision.tests (Fin d) (2*k) := by
  rintro _ ⟨L,hL,hNF,σ,q,hd,hdeg,hht,rfl⟩
  letI := hL
  letI := hNF
  exact mem_tests σ q hd hdeg hht

/-- Relative separation tests only polynomials that are nonzero
somewhere on the given affine locus. -/
def SeparatedOn (S : Set (Fin d → ℂ)) (y : Fin d → ℂ) : Prop :=
  y ∈ S ∧ ∃ c : ℕ, ∀ᶠ k : ℕ in atTop, ∀ p ∈ affineTests d k,
    (∃ x ∈ S, eval x p ≠ 0) → Real.exp (-((k : ℝ)^c)) ≤ ‖eval y p‖

theorem Separated.on (hy : Separated y) {S : Set (Fin d → ℂ)} (hS : y ∈ S) :
    SeparatedOn S y := by
  refine ⟨hS,exponent d + 1,?_⟩
  filter_upwards [hy.joint_logHeight] with k hk p hp hn
  obtain ⟨L,hL,hNF,σ,q,hd,hdeg,hht,rfl⟩ := hp
  letI := hL
  letI := hNF
  have hq : q ≠ 0 := by
    obtain ⟨x,_,hx⟩ := hn
    intro h
    simp [h] at hx
  simpa only [eval₂_eq_eval_map] using hk L hL hNF σ q hq hd hdeg hht

/-- A bound valid at every degree and every coefficient size,
with a threshold depending only on the chosen parameter. -/
theorem Separated.integer_bound (hy : Separated y) :
    ∃ c : ℕ, ∀ D H : ℕ, ∀ p : MvPolynomial (Fin d) ℤ, p ≠ 0 → p.totalDegree ≤ D →
      (∀ e, (p.coeff e).natAbs ≤ 2^H) →
      Real.exp (-(((c+D+H : ℕ) : ℝ)^exponent d)) ≤ ‖eval₂ (Int.castRingHom ℂ) y p‖ := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp hy.integer
  refine ⟨a, fun D H p hn hd hH => ha (a + D + H) (by omega) p hn (by omega) fun e => ?_⟩
  exact (hH e).trans (Nat.pow_le_pow_right (by decide) (by omega))

end ZilberPink.Separation
