import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import ZilberPink.MahlerBox

/-!
# Integer equations from bounds at every complex embedding

Let `x` belong to a number field and let `N` be a positive integer
such that `N * x` is integral over the integers. Substituting
`N * X` in the integral minimal polynomial of `N * x` gives one
equation for all conjugates of `x`. If every conjugate of `N * x`
has norm at most `B`, this equation has Mahler measure at most
`(max B N) ^ d` for any bound `d` on the degree of the field.
-/

namespace ZilberPink.HeightBox

open Polynomial

variable {K : Type*} [Field K] [NumberField K] {x y : K}
variable {N d h : ℕ} {B : ℝ}

theorem integral_minpoly_degree (hy : IsIntegral ℤ y) :
    (minpoly ℤ y).natDegree ≤ Module.finrank ℚ K := by
  rw [← (minpoly.monic hy).natDegree_map (algebraMap ℤ ℚ),
    ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hy]
  exact minpoly.natDegree_le y

/-- Every complex root extends to an embedding of the field. -/
theorem integral_minpoly_root_iff (hy : IsIntegral ℤ y) (z : ℂ) :
    aeval z (minpoly ℤ y) = 0 ↔ ∃ σ : K →+* ℂ, σ y = z := by
  change _ ↔ z ∈ Set.range (fun σ : K →+* ℂ => σ y)
  rw [NumberField.Embeddings.range_eval_eq_rootSet_minpoly,
    mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsSeparable.isIntegral ℚ y)),
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hy, aeval_map_algebraMap]

theorem integral_minpoly_bounds (hy : IsIntegral ℤ y) (hB : ∀ σ : K →+* ℂ, ‖σ y‖ ≤ B) :
    (minpoly ℤ y).Monic ∧ (minpoly ℤ y).natDegree ≤ Module.finrank ℚ K ∧
      ∀ z ∈ ((minpoly ℤ y).map (Int.castRingHom ℂ)).roots, ‖z‖ ≤ B := by
  refine ⟨minpoly.monic hy, integral_minpoly_degree hy, fun z hz => ?_⟩
  change z ∈ (minpoly ℤ y).aroots ℂ at hz
  obtain ⟨σ, rfl⟩ := (integral_minpoly_root_iff hy z).mp (mem_aroots.mp hz).2
  exact hB σ

/-- The integer equation obtained by clearing a denominator. -/
noncomputable def clearedEquation (N : ℕ) (x : K) : Polynomial ℤ :=
  (minpoly ℤ ((N : K) * x)).comp (C (N : ℤ) * X)

omit [NumberField K] in
theorem aeval_clearedEquation (N : ℕ) (x : K) (z : ℂ) :
    aeval z (clearedEquation N x) = aeval ((N : ℂ) * z) (minpoly ℤ ((N : K) * x)) := by
  rw [clearedEquation, aeval_comp, map_mul, aeval_C, aeval_X, map_natCast]

/-- The leading coefficient compensates for scaling the roots. -/
theorem mahlerMeasure_le_of_scaled_roots {q : Polynomial ℂ} {t : ℝ} (ht : 1 ≤ t)
    (hd : q.natDegree ≤ d) (hl : ‖q.leadingCoeff‖ = t ^ q.natDegree)
    (hr : ∀ z ∈ q.roots, t * ‖z‖ ≤ B) : q.mahlerMeasure ≤ max B t ^ d := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  let a := max B t / t
  have ha : 1 ≤ a := (le_div_iff₀ ht0).mpr (by simp)
  let g := fun z : ℂ => max 1 ‖z‖
  have hg : ∀ z ∈ q.roots, 0 ≤ g z := fun _ _ => zero_le_one.trans (le_max_left _ _)
  have hb (z : ℂ) (hz : z ∈ q.roots) : g z ≤ a := by
    apply max_le ha
    apply (le_div_iff₀ ht0).mpr
    rw [mul_comm]
    exact (hr z hz).trans (le_max_left _ _)
  have hp : (q.roots.map g).prod ≤ a ^ q.roots.card := by
    simpa only [Multiset.map_const', Multiset.prod_replicate] using
      Multiset.prod_map_le_prod_map₀ g (fun _ => a) hg hb
  calc
    q.mahlerMeasure = t ^ q.natDegree * (q.roots.map g).prod := by
      rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hl]
    _ ≤ t ^ q.natDegree * a ^ q.natDegree :=
      mul_le_mul_of_nonneg_left (hp.trans (pow_le_pow_right₀ ha q.card_roots')) (by positivity)
    _ = max B t ^ q.natDegree := by rw [← mul_pow, show t * a = max B t from mul_div_cancel₀ _ ht0.ne']
    _ ≤ max B t ^ d := pow_le_pow_right₀ (ht.trans (le_max_right _ _)) hd

theorem clearedEquation_spec (hN : 0 < N) (hx : IsIntegral ℤ ((N : K) * x))
    (hd : Module.finrank ℚ K ≤ d) (hB : ∀ σ : K →+* ℂ, ‖σ ((N : K) * x)‖ ≤ B) :
    let p := clearedEquation N x
    p ≠ 0 ∧ p.natDegree ≤ d ∧ (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ max B (N : ℝ) ^ d ∧
      ∀ σ : K →+* ℂ, aeval (σ x) p = 0 := by
  let p := clearedEquation N x
  have hn : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have hdeg : p.natDegree = (minpoly ℤ ((N : K) * x)).natDegree := by
    rw [show p = clearedEquation N x from rfl, clearedEquation, natDegree_comp,
      natDegree_C_mul_X _ hn, mul_one]
  have hl : p.leadingCoeff = (N : ℤ) ^ p.natDegree := by
    rw [hdeg, show p = clearedEquation N x from rfl, clearedEquation,
      leadingCoeff_comp (by rw [natDegree_C_mul_X _ hn]; decide),
      (minpoly.monic hx).leadingCoeff, leadingCoeff_C_mul_X, one_mul]
  have hp : p ≠ 0 := leadingCoeff_ne_zero.mp (hl.symm ▸ pow_ne_zero _ hn)
  have hdp : p.natDegree ≤ d := hdeg.le.trans ((integral_minpoly_degree hx).trans hd)
  refine ⟨hp, hdp, ?_, fun σ => ?_⟩
  · let q := p.map (Int.castRingHom ℂ)
    have hq : ‖q.leadingCoeff‖ = (N : ℝ) ^ q.natDegree := by
      rw [show q = p.map (Int.castRingHom ℂ) from rfl,
        leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int,
        natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int, hl,
        map_pow, map_natCast, norm_pow, Complex.norm_natCast]
    apply mahlerMeasure_le_of_scaled_roots (by exact_mod_cast hN : 1 ≤ (N : ℝ))
      (natDegree_map_le.trans hdp) hq
    intro z hz
    change z ∈ p.aroots ℂ at hz
    have he : aeval z (clearedEquation N x) = 0 := (mem_aroots.mp hz).2
    rw [aeval_clearedEquation] at he
    obtain ⟨σ, hσ⟩ := (integral_minpoly_root_iff hx _).mp he
    simpa only [hσ, norm_mul, Complex.norm_natCast] using hB σ
  · rw [aeval_clearedEquation]
    exact (integral_minpoly_root_iff hx _).mpr ⟨σ, by rw [map_mul, map_natCast]⟩

/-- A bound by `2 ^ h` on the denominator and all conjugates of
the integral numerator gives the explicit coefficient index. -/
theorem mem_scalars_of_numberField (hN : 0 < N) (hx : IsIntegral ℤ ((N : K) * x))
    (hd : Module.finrank ℚ K ≤ d) (hn : (N : ℝ) ≤ 2 ^ h)
    (hB : ∀ σ : K →+* ℂ, ‖σ ((N : K) * x)‖ ≤ 2 ^ h) (σ : K →+* ℂ) :
    σ x ∈ scalars (d + h * d) := by
  obtain ⟨hp, hd', hm, he⟩ := clearedEquation_spec hN hx hd hB
  rw [max_eq_left hn, ← pow_mul] at hm
  exact mem_scalars_of_mahlerMeasure hp hd' hm (he σ)

end ZilberPink.HeightBox
