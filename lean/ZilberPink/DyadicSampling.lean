import ZilberPink.CubeSampling
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Simultaneous sampling at all precisions (§8.2)

Use the derivative threshold 2⁻ᵏ and the value threshold 2⁻³ᵏ/C.
Summing the excluded measures over all k costs at most half of
the domain if C is large enough. This gives one ordinary point
and a cubic inequality there for every test with small value.
-/

namespace ZilberPink.Sampling

open Set MeasureTheory

private theorem dyadic_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (h : ∀ k : ℕ, y ≤ ((1 / 2 : ℝ) ^ k) ^ 3 → x ≤ (1 / 2 : ℝ) ^ k) :
    x ^ 3 ≤ 8 * y := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [hy]
  have hf : ∃ k : ℕ, (1 / 2 : ℝ) ^ k < x :=
    exists_pow_lt_of_lt_one hx one_half_lt_one
  have hh := Nat.find_spec hf
  cases he : Nat.find hf with
  | zero =>
    rw [he] at hh
    exact (hh.not_ge (h 0 (by simpa using hy'))).elim
  | succ k =>
    have ha : x ≤ (1 / 2 : ℝ) ^ k :=
      le_of_not_gt (Nat.find_min hf (by rw [he]; exact Nat.lt_succ_self _))
    rw [he] at hh
    have hb : ((1 / 2 : ℝ) ^ (k + 1)) ^ 3 ≤ y :=
      le_of_not_gt (fun hs => hh.not_ge (h (k + 1) hs.le))
    calc
      x ^ 3 ≤ ((1 / 2 : ℝ) ^ k) ^ 3 := pow_le_pow_left₀ hx.le ha _
      _ = 8 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 3 := by rw [pow_succ _ k]; ring
      _ ≤ 8 * y := mul_le_mul_of_nonneg_left hb (by norm_num)

private theorem volume_step {δ M C N : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hn : 0 ≤ N) (hc : 0 < C) (hb : 16 * N * (2 * M + 1) ≤ C) :
    N * ((2 * M / δ + 1) * (4 * (δ ^ 3 / C) / δ)) ≤ δ / 4 := by
  have he : N * ((2 * M / δ + 1) * (4 * (δ ^ 3 / C) / δ)) =
      (16 * N * (2 * M + δ) / C) * (δ / 4) := by
    field_simp
    ring
  rw [he]
  have h : 16 * N * (2 * M + δ) ≤ C :=
    (mul_le_mul_of_nonneg_left (by linarith : 2 * M + δ ≤ 2 * M + 1)
      (by positivity : 0 ≤ 16 * N)).trans hb
  exact mul_le_of_le_one_left (by positivity) ((div_le_one hc).mpr h)

variable {X I E : Type*} [MeasurableSpace X] [Fintype I] [NormedAddCommGroup E]
variable {μ : Measure X} {D : Set X} {f d : I → X → E} {M C : ℝ}

/-- One point simultaneously controls all specified value-derivative
pairs. Only the measure estimate on each pair is needed. -/
theorem simultaneous (hD : μ D = 1) (hC : 0 < C)
    (hsize : 16 * Fintype.card I * (2 * M + 1) ≤ C)
    (hvol : ∀ i (τ δ : ℝ), 0 ≤ τ → 0 < δ →
      μ {z ∈ D | ‖f i z‖ ≤ τ ∧ δ < ‖d i z‖} ≤
        ENNReal.ofReal ((2 * M / δ + 1) * (4 * τ / δ))) :
    ∃ z ∈ D, ∀ i, C * ‖f i z‖ ≤ 1 → ‖d i z‖ ^ 3 ≤ 8 * (C * ‖f i z‖) := by
  let b := fun k : ℕ => (1 / 2 : ℝ) ^ k
  let U := fun k i => {z ∈ D | ‖f i z‖ ≤ b k ^ 3 / C ∧ b k < ‖d i z‖}
  have hb (k) : 0 < b k := pow_pos one_half_pos k
  have hv (k) : μ (⋃ i, U k i) ≤ ENNReal.ofReal (b k / 4) := by
    let A := (2 * M / b k + 1) * (4 * (b k ^ 3 / C) / b k)
    have hk := hb k
    calc
      _ ≤ ∑ i, μ (U k i) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _ : I, ENNReal.ofReal A := Finset.sum_le_sum fun i _ =>
        hvol i _ _ (by positivity) hk
      _ = ENNReal.ofReal (Fintype.card I * A) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg (Fintype.card I)), ENNReal.ofReal_natCast]
        simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (volume_step hk (pow_le_one₀ one_half_pos.le one_half_lt_one.le) (by positivity)
          hC hsize)
  have hs : HasSum (fun k => b k / 4) (1 / 2) := by
    convert hasSum_geometric_two.div_const 4 using 1
    norm_num
  have hlt : μ (⋃ k, ⋃ i, U k i) < μ D := calc
    _ ≤ ∑' k, μ (⋃ i, U k i) := measure_iUnion_le _
    _ ≤ ∑' k, ENNReal.ofReal (b k / 4) := ENNReal.tsum_le_tsum hv
    _ = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => div_nonneg (hb k).le (by norm_num))
        hs.summable, hs.tsum_eq]
    _ < μ D := by rw [hD]; norm_num
  obtain ⟨z, hz, hbad⟩ := not_subset.mp (fun h => hlt.not_ge (measure_mono h))
  refine ⟨z, hz, fun i hi => dyadic_bound (norm_nonneg _) (by positivity) hi ?_⟩
  intro k hk
  by_contra! hlarge
  exact hbad (mem_iUnion_of_mem k (mem_iUnion_of_mem i
    ⟨hz, (le_div_iff₀ hC).mpr (by rw [mul_comm]; exact hk), hlarge⟩))

/-- Derivatives are taken along one coordinate line for each test. To
sample all partial derivatives use the product of the test and axis indices. -/
theorem simultaneous_cube {n : ℕ} [NormedSpace ℝ E]
    (axes : I → Fin (n + 1)) {f d : I → (Fin (n + 1) → ℝ) → E}
    (hM : 0 ≤ M) (hC : 0 < C) (hsize : 16 * Fintype.card I * (2 * M + 1) ≤ C)
    (hc : ∀ i, ContinuousOn (f i) (cube (n + 1)))
    (hd : ∀ i, ContinuousOn (d i) (cube (n + 1)))
    (hf : ∀ i z, z ∈ cube n → ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun y => f i ((axes i).insertNth y z)) (d i ((axes i).insertNth x z)) (Icc 0 1) x)
    (hl : ∀ i z, z ∈ cube n → ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖d i ((axes i).insertNth y z) - d i ((axes i).insertNth x z)‖ ≤ M * |y - x|) :
    ∃ z ∈ cube (n + 1), ∀ i, C * ‖f i z‖ ≤ 1 → ‖d i z‖ ^ 3 ≤ 8 * (C * ‖f i z‖) := by
  apply simultaneous (volume_cube_eq_one _) hC hsize
  exact fun i _ _ ht hδ => volume_cube (axes i) (hc i) (hd i) (hf i) (hl i) hM ht hδ

end ZilberPink.Sampling
