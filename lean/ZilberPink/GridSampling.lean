import Mathlib.Analysis.Complex.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Lemmas

/-!
# Sampling outside a finite union of polynomial zero sets

Grid interpolation applies to the product of the polynomials, even
in zero variables. A translated dyadic grid gives rational offsets
in an arbitrarily small polydisk around a prescribed complex point.
-/

namespace ZilberPink.GridSampling

open MvPolynomial

variable {I : Type} [Finite I]

theorem exists_on_grid (F : Finset (MvPolynomial I ℂ)) (hF : ∀ f ∈ F, f ≠ 0)
    (S : I → Finset ℂ) (hs : ∀ i, (∑ f ∈ F, f.totalDegree) < (S i).card) :
    ∃ x : I → ℂ, (∀ i, x i ∈ S i) ∧ ∀ f ∈ F, eval x f ≠ 0 := by
  classical
  let P := ∏ f ∈ F, f
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr hF
  have hd (i : I) : P.degreeOf i < (S i).card :=
    ((degreeOf_le_totalDegree P i).trans (totalDegree_finsetProd F id)).trans_lt (hs i)
  by_contra! he
  apply hP
  apply eq_zero_of_eval_zero_at_prod_finset P S hd
  intro x hx
  obtain ⟨f, hf, heq⟩ := he x hx
  rw [show P = ∏ g ∈ F, g from rfl, map_prod]
  exact Finset.prod_eq_zero hf heq

/-- Dyadic offsets with a common denominator before reduction. -/
def offset (N j : ℕ) : ℚ := (j : ℚ) / (2 ^ N : ℕ)

theorem den_offset_dvd (N j : ℕ) : (offset N j).den ∣ 2 ^ N := by
  rw [offset, Rat.natCast_div_eq_divInt, ← Int.natCast_dvd_natCast]
  exact Rat.den_dvd _ _

theorem den_offset_le (N j : ℕ) : (offset N j).den ≤ 2 ^ N :=
  Nat.le_of_dvd (by positivity) (den_offset_dvd N j)

theorem norm_offset_lt (L e j : ℕ) (hj : j < 2 ^ e) :
    ‖(offset (L + e) j : ℂ)‖ < 1 / (2 : ℝ) ^ L := by
  rw [offset, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, norm_div,
    Complex.norm_natCast, Complex.norm_natCast, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul, mul_comm ((2 : ℝ) ^ L)]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hj) (by positivity)

/-- Each offset has numerator at most the sum of the degrees and
common denominator `2 ^ (L + e)`, with distance strictly less
than `2 ^ (-L)` from the center in each coordinate. -/
theorem exists_dyadic (F : Finset (MvPolynomial I ℂ)) (hF : ∀ f ∈ F, f ≠ 0)
    (center : I → ℂ) (L e : ℕ) (hdeg : (∑ f ∈ F, f.totalDegree) < 2 ^ e) :
    ∃ q : I → ℚ, (∀ i, ∃ j ≤ ∑ f ∈ F, f.totalDegree, q i = offset (L + e) j) ∧
      (∀ i, (q i).den ≤ 2 ^ (L + e)) ∧ (∀ i, ‖(q i : ℂ)‖ < 1 / (2 : ℝ) ^ L) ∧
      ∀ f ∈ F, eval (fun i => center i + (q i : ℂ)) f ≠ 0 := by
  classical
  let D := ∑ f ∈ F, f.totalDegree
  let a (i : I) (j : ℕ) := center i + (offset (L + e) j : ℂ)
  have hi (i : I) : Function.Injective (a i) := by
    intro j k he
    have he' : offset (L + e) j = offset (L + e) k :=
      Rat.cast_injective (add_left_cancel he)
    exact Nat.cast_injective ((div_left_inj' (by positivity : ((2 ^ (L + e) : ℕ) : ℚ) ≠ 0)).mp he')
  let S (i : I) := (Finset.range (D + 1)).image (a i)
  have hs (i : I) : D < (S i).card := by
    simp only [S, Finset.card_image_of_injective _ (hi i), Finset.card_range]
    exact Nat.lt_succ_self D
  obtain ⟨x, hx, he⟩ := exists_on_grid F hF S hs
  choose j hj hjx using fun i => Finset.mem_image.mp (hx i)
  have hb (i : I) : j i ≤ D := Nat.le_of_lt_succ (Finset.mem_range.mp (hj i))
  refine ⟨fun i => offset (L + e) (j i), fun i => ⟨j i, hb i, rfl⟩,
    fun i => den_offset_le _ _, fun i => norm_offset_lt _ _ _ ((hb i).trans_lt hdeg), ?_⟩
  change ∀ f ∈ F, eval (fun i => a i (j i)) f ≠ 0
  rw [funext hjx]
  exact he

theorem common_denominator_le (L D : ℕ) :
    2 ^ (L + (Nat.log 2 (D + 1) + 1)) ≤ 2 ^ (L + 1) * (D + 1) := by
  rw [show L + (Nat.log 2 (D + 1) + 1) = (L + 1) + Nat.log 2 (D + 1) by omega, pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))

/-- Choosing the grid size logarithmically gives a denominator bound
linear in the sum of the degrees for a fixed radius. -/
theorem exists_dyadic_bounded (F : Finset (MvPolynomial I ℂ)) (hF : ∀ f ∈ F, f ≠ 0)
    (center : I → ℂ) (L : ℕ) :
    let D := ∑ f ∈ F, f.totalDegree
    ∃ q : I → ℚ, (∀ i, ∃ j ≤ D, q i = offset (L + (Nat.log 2 (D + 1) + 1)) j) ∧
      (∀ i, (q i).den ≤ 2 ^ (L + 1) * (D + 1)) ∧ (∀ i, ‖(q i : ℂ)‖ < 1 / (2 : ℝ) ^ L) ∧
      ∀ f ∈ F, eval (fun i => center i + (q i : ℂ)) f ≠ 0 := by
  let D := ∑ f ∈ F, f.totalDegree
  let e := Nat.log 2 (D + 1) + 1
  have he : D < 2 ^ e :=
    (Nat.lt_succ_self D).trans (Nat.lt_pow_succ_log_self (by decide) _)
  have hd := common_denominator_le L D
  obtain ⟨q, hq, hb, hn, hf⟩ := exists_dyadic F hF center L e he
  exact ⟨q, hq, fun i => (hb i).trans hd, hn, hf⟩

/-- Radius-dependent bound for any positive real polydisk radius. -/
theorem exists_in_polydisk (F : Finset (MvPolynomial I ℂ)) (hF : ∀ f ∈ F, f ≠ 0)
    (center : I → ℂ) {r : ℝ} (hr : 0 < r) :
    let D := ∑ f ∈ F, f.totalDegree
    ∃ (N : ℕ) (q : I → ℚ), 2 ^ N ≤ 4 * ⌈1 / r⌉₊ * (D + 1) ∧
      (∀ i, ∃ j ≤ D, q i = offset N j) ∧ (∀ i, ‖(q i : ℂ)‖ < r) ∧
      ∀ f ∈ F, eval (fun i => center i + (q i : ℂ)) f ≠ 0 := by
  let B := ⌈1 / r⌉₊
  have hb : 0 < B := Nat.ceil_pos.mpr (by positivity)
  let L := Nat.log 2 B + 1
  have hL : 1 / (2 : ℝ) ^ L < r := by
    have hB : B < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) _
    have hB' : (B : ℝ) < (2 : ℝ) ^ L := by exact_mod_cast hB
    exact (div_lt_iff₀ (by positivity)).mpr (by
      rw [mul_comm]
      exact (div_lt_iff₀ hr).mp ((Nat.le_ceil (1 / r)).trans_lt hB'))
  have hd : 2 ^ (L + 1) ≤ 4 * B := by
    rw [show L + 1 = 2 + Nat.log 2 B by unfold L; omega, pow_add]
    exact Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 2 hb.ne')
  let D := ∑ f ∈ F, f.totalDegree
  obtain ⟨q, hq, _, hn, hf⟩ := exists_dyadic_bounded F hF center L
  exact ⟨L + (Nat.log 2 (D + 1) + 1), q,
    (common_denominator_le L D).trans (Nat.mul_le_mul_right _ hd), hq,
    fun i => (hn i).trans hL, hf⟩

end ZilberPink.GridSampling
