import ZilberPink.ListVanishing
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Logarithmic heights of integral tests

A polynomial bound on integer coefficient sizes gives a subpower bound
on their individual logarithmic heights over the rationals. The number
of tests at each index may grow without a prescribed bound.
-/

namespace ZilberPink.Precision

open Filter MvPolynomial

variable {l : Filter ℕ} {u : ℕ → ℕ}

theorem subpower_floor_logb_two (hu : Tendsto u l atTop) :
    Subpower l (fun a => ⌊Real.logb 2 (u a : ℝ)⌋₊) u := by
  have ht : Tendsto (fun a => (u a : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hu
  intro k
  have h := (Real.isLittleO_pow_logb_id_atTop (b := 2) (n := k)).bound zero_lt_one
  filter_upwards [ht.eventually h, ht.eventually (eventually_ge_atTop 1)] with a ha ha1
  have hl : 0 ≤ Real.logb 2 (u a : ℝ) := Real.logb_nonneg (by norm_num) ha1
  have hb : Real.logb 2 (u a : ℝ) ^ k ≤ (u a : ℝ) := by
    simpa only [id_eq, one_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl k),
      abs_of_nonneg (zero_le_one.trans ha1)] using ha
  have hf := (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hl) k).trans hb
  exact_mod_cast hf

theorem logHeight_intCast (z : ℤ) :
    Height.logHeight₁ (z : ℚ) = Real.log (max ‖(z : ℂ)‖ 1) := by
  rw [Rat.logHeight₁_eq_log_max, Rat.num_intCast, Rat.den_intCast, Nat.cast_max, Nat.cast_one,
    Nat.cast_natAbs, Int.cast_abs, Complex.norm_intCast]

private theorem height_bound {x C : ℝ} {N : ℕ} (hx : 2 ≤ x) (hC : C ≤ x)
    {z : ℤ} (hz : ‖(z : ℂ)‖ ≤ C * (1 + x) ^ N) :
    Height.logHeight₁ (z : ℚ) ≤
      (((2 * N + 1) * (⌊Real.logb 2 x⌋₊ + 1) : ℕ) : ℝ) * Real.log 2 := by
  have hx1 : 1 ≤ x := one_le_two.trans hx
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have hh : 1 + x ≤ x ^ 2 := by nlinarith
  have he : C * (1 + x) ^ N ≤ x ^ (2 * N + 1) := by
    rw [pow_succ', pow_mul]
    exact mul_le_mul hC (pow_le_pow_left₀ (by positivity) hh _) (by positivity) hx0
  have hl : Real.log x ≤ ((⌊Real.logb 2 x⌋₊ + 1 : ℕ) : ℝ) * Real.log 2 := by
    apply (div_le_iff₀ (Real.log_pos one_lt_two)).mp
    rw [Real.log_div_log]
    exact (Nat.lt_succ_floor _).le
  rw [logHeight_intCast]
  calc
    _ ≤ Real.log (x ^ (2 * N + 1)) :=
      Real.log_le_log (zero_lt_one.trans_le (le_max_right _ _))
        (max_le (hz.trans he) (one_le_pow₀ hx1))
    _ ≤ _ := by
      rw [Real.log_pow, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)

open scoped Classical in
/-- Bounded degree and polynomial growth of integral coefficients suffice for
the varying lists to have low logarithmic height. -/
theorem lowHeightList_of_integral {I : Type} {E : ℕ → Finset (MvPolynomial I ℤ)}
    {D N : ℕ} {C : ℝ} (hu : Tendsto u l atTop)
    (hd : ∀ᶠ a in l, ∀ p ∈ E a, p.totalDegree ≤ D)
    (hh : ∀ᶠ a in l, ∀ p ∈ E a, ∀ e, ‖((p.coeff e : ℤ) : ℂ)‖ ≤ C * (1 + (u a : ℝ)) ^ N) :
    LowHeightList l u (fun a => (E a).image (map (Int.castRingHom ℂ))) := by
  let k := fun a => max (max 1 D) ((2 * N + 1) * (⌊Real.logb 2 (u a : ℝ)⌋₊ + 1))
  have hk : Subpower l k u := (subpower_const hu _).max ((subpower_const hu _).mul
    ((subpower_floor_logb_two hu).add hu (subpower_const hu 1)))
  apply lowHeightList_of_tests hu hk
  have ht : Tendsto (fun a => (u a : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hu
  filter_upwards [hd, hh, ht.eventually (eventually_ge_atTop 2), ht.eventually (eventually_ge_atTop C)]
    with a hda hha hx hC p hp
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  refine ⟨ℚ, inferInstance, inferInstance, algebraMap ℚ ℂ, map (Int.castRingHom ℚ) q,
    ?_, ?_, ?_, ?_⟩
  · rw [Module.finrank_self]
    exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (Finset.sup_mono (support_map_subset _ q)).trans
      ((hda q hq).trans ((le_max_right _ _).trans (le_max_left _ _)))
  · intro e
    rw [coeff_map, Module.finrank_self, Nat.cast_one, mul_one]
    refine (height_bound hx hC (hha q hq e)).trans ?_
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) (by positivity)
  · rw [MvPolynomial.map_map]
    exact congrArg (fun f : ℤ →+* ℂ => map f q) (Subsingleton.elim _ _)

end ZilberPink.Precision
