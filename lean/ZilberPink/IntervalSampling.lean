import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Sampling in one real direction

If the derivative varies by at most half the threshold on a
short interval, points with small value and large derivative fit
in one interval of controlled length. Subdivision gives an
explicit volume bound on the unit interval. The target can be
any real normed space, in particular the complex numbers.
-/

namespace ZilberPink.Sampling

open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Points to exclude when testing a function against its derivative. -/
def excluded (f d : ℝ → E) (a b τ δ : ℝ) : Set ℝ :=
  {x ∈ Icc a b | ‖f x‖ ≤ τ ∧ δ < ‖d x‖}

variable {f d : ℝ → E} {a b M τ δ : ℝ}

/-- The distance between two excluded points on a short interval. -/
theorem dist_le (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (d x) (Icc a b) x)
    (hd : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ‖d y - d x‖ ≤ M * |y - x|)
    (hM : 0 ≤ M) (hδ : 0 < δ) (hlen : M * (b - a) ≤ δ / 2)
    {x y : ℝ} (hx : x ∈ excluded f d a b τ δ) (hy : y ∈ excluded f d a b τ δ) :
    dist x y ≤ 4 * τ / δ := by
  let g := fun t => f t - t • d x
  have hg (t) (ht : t ∈ Icc a b) : HasDerivWithinAt g (d t - d x) (Icc a b) t := by
    simpa only [one_smul, id_eq] using
      (hf t ht).sub ((hasDerivWithinAt_id t (Icc a b)).smul_const (d x))
  have hbound (t) (ht : t ∈ Icc a b) : ‖d t - d x‖ ≤ δ / 2 := by
    have ht' : |t - x| ≤ b - a := by
      rw [abs_le]
      constructor <;> linarith only [ht.1, ht.2, hx.1.1, hx.1.2]
    exact (hd x hx.1 t ht).trans ((mul_le_mul_of_nonneg_left ht' hM).trans hlen)
  have hv := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hg hbound hx.1 hy.1
  have he : (y - x) • d x = (f y - f x) - (g y - g x) := by
    simp only [g, sub_smul]
    abel
  have hp : |y - x| * δ ≤ 2 * τ + δ / 2 * |y - x| := by
    calc
      _ ≤ |y - x| * ‖d x‖ := mul_le_mul_of_nonneg_left hx.2.2.le (abs_nonneg _)
      _ = ‖(y - x) • d x‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖f y - f x‖ + ‖g y - g x‖ := by rw [he]; exact norm_sub_le _ _
      _ ≤ _ := add_le_add ((norm_sub_le _ _).trans (by linarith only [hx.2.1, hy.2.1])) hv
  rw [Real.dist_eq, abs_sub_comm, le_div_iff₀ hδ]
  linarith only [hp]

/-- All excluded points on the short interval fit in a single
interval of length `4 * τ / δ`. -/
theorem short_interval (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (d x) (Icc a b) x)
    (hd : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ‖d y - d x‖ ≤ M * |y - x|)
    (hM : 0 ≤ M) (hδ : 0 < δ) (hlen : M * (b - a) ≤ δ / 2) :
    ∃ z : ℝ, excluded f d a b τ δ ⊆ Icc z (z + 4 * τ / δ) := by
  let S := excluded f d a b τ δ
  have hb : BddBelow S := ⟨a, fun _ hx => hx.1.1⟩
  refine ⟨sInf S, fun x hx => ⟨csInf_le hb hx, ?_⟩⟩
  apply sub_le_iff_le_add.mp
  apply le_csInf (show S.Nonempty from ⟨x, hx⟩)
  intro y hy
  have h := dist_le hf hd hM hδ hlen hx hy
  rw [Real.dist_eq, abs_le] at h
  linarith only [h.2]

theorem volume_short (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (d x) (Icc a b) x)
    (hd : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ‖d y - d x‖ ≤ M * |y - x|)
    (hM : 0 ≤ M) (hδ : 0 < δ) (hlen : M * (b - a) ≤ δ / 2) :
    volume (excluded f d a b τ δ) ≤ ENNReal.ofReal (4 * τ / δ) := by
  obtain ⟨z, hz⟩ := short_interval (τ := τ) hf hd hM hδ hlen
  simpa only [Real.volume_Icc, add_sub_cancel_left] using measure_mono (μ := volume) hz

private theorem unit_grid {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : x ∈ Icc 0 1) :
    ∃ i : Fin N, x ∈ Icc ((i.val : ℝ) / N) ((i.val + 1 : ℝ) / N) := by
  have hp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases hx.2.eq_or_lt with rfl | hl
  · refine ⟨⟨N - 1, by omega⟩, ?_⟩
    have he : ((N - 1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast (show N - 1 + 1 = N by omega)
    exact ⟨(div_le_one hp).mpr (by linarith), (one_le_div hp).mpr he.ge⟩
  have h₀ : 0 ≤ x * N := mul_nonneg hx.1 hp.le
  have hi : ⌊x * N⌋₊ < N := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    exact (Nat.floor_le h₀).trans_lt (by simpa using mul_lt_mul_of_pos_right hl hp)
  exact ⟨⟨_, hi⟩, (div_le_iff₀ hp).mpr (Nat.floor_le h₀),
    (le_div_iff₀ hp).mpr (Nat.lt_floor_add_one _).le⟩

/-- Any sufficiently fine equal subdivision gives a volume bound. -/
theorem volume_grid (hf : ∀ x ∈ Icc 0 1, HasDerivWithinAt f (d x) (Icc 0 1) x)
    (hd : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, ‖d y - d x‖ ≤ M * |y - x|)
    (hM : 0 ≤ M) (hδ : 0 < δ) {N : ℕ} (hN : 0 < N) (hlen : 2 * M ≤ N * δ) :
    volume (excluded f d 0 1 τ δ) ≤ ENNReal.ofReal (N * (4 * τ / δ)) := by
  have hp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let a := fun i : Fin N => (i.val : ℝ) / N
  let b := fun i : Fin N => (i.val + 1 : ℝ) / N
  let S := fun i : Fin N => excluded f d (a i) (b i) τ δ
  have hs (i : Fin N) : Icc (a i) (b i) ⊆ Icc 0 1 := by
    apply Icc_subset_Icc (div_nonneg (Nat.cast_nonneg _) hp.le)
    apply (div_le_one hp).mpr
    exact_mod_cast (show i.val + 1 ≤ N from i.isLt)
  have hb (i : Fin N) : M * (b i - a i) ≤ δ / 2 := by
    have he : M * (b i - a i) = M / N := by simp only [a, b]; ring
    rw [he, div_le_iff₀ hp]
    linarith only [hlen]
  have hv (i : Fin N) : volume (S i) ≤ ENNReal.ofReal (4 * τ / δ) :=
    volume_short (fun x hx => (hf x (hs i hx)).mono (hs i))
      (fun x hx y hy => hd x (hs i hx) y (hs i hy)) hM hδ (hb i)
  have hc : excluded f d 0 1 τ δ ⊆ ⋃ i, S i := by
    intro x hx
    obtain ⟨i, hi⟩ := unit_grid hN hx.1
    exact mem_iUnion.mpr ⟨i, hi, hx.2⟩
  calc
    _ ≤ volume (⋃ i, S i) := measure_mono hc
    _ ≤ ∑ i, volume (S i) := measure_iUnion_fintype_le volume S
    _ ≤ ∑ _i : Fin N, ENNReal.ofReal (4 * τ / δ) := Finset.sum_le_sum fun i _ => hv i
    _ = _ := by simp [ENNReal.ofReal_mul hp.le]

/-- The unit interval estimate, including the case of a constant derivative. -/
theorem volume_unit (hf : ∀ x ∈ Icc 0 1, HasDerivWithinAt f (d x) (Icc 0 1) x)
    (hd : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, ‖d y - d x‖ ≤ M * |y - x|)
    (hM : 0 ≤ M) (hτ : 0 ≤ τ) (hδ : 0 < δ) :
    volume (excluded f d 0 1 τ δ) ≤ ENNReal.ofReal ((2 * M / δ + 1) * (4 * τ / δ)) := by
  let N := ⌊2 * M / δ⌋₊ + 1
  have h₀ : 0 ≤ 2 * M / δ := by positivity
  have hl : 2 * M ≤ (N : ℝ) * δ := (div_le_iff₀ hδ).mp (by
    simpa [N] using (Nat.lt_floor_add_one (2 * M / δ)).le)
  have hu : (N : ℝ) ≤ 2 * M / δ + 1 := by
    simpa [N] using add_le_add_right (Nat.floor_le h₀) 1
  exact (volume_grid hf hd hM hδ (Nat.succ_pos _) hl).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hu (by positivity)))

end ZilberPink.Sampling
