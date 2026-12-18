import ZilberPink.DyadicSampling
import ZilberPink.Residue

/-!
# From sampling on ordinary cubes to negligible derivatives (§8.2)

The index set of tests can vary and can be empty. A sequence
of test values need only come from the list eventually. The
choice of samples works simultaneously for all such sequences.
-/

namespace ZilberPink.Sampling

open Set Filter Precision
open scoped Topology

variable {l : Filter ℕ} {u : ℕ → ℕ} {g : ℝ}

theorem negligible_of_cubic (hu : 0 ≤ g ∧ Tendsto u l atTop)
    {C : ℕ → ℝ} {x y : ℕ → ℂ} (hC : Moderate l u g (fun n => (C n : ℂ)))
    (h : ∀ᶠ n in l, 0 ≤ C n ∧ (C n * ‖x n‖ ≤ 1 → ‖y n‖ ^ 3 ≤ 8 * (C n * ‖x n‖)))
    (hx : Negligible l u g x) : Negligible l u g y := by
  have hp := Moderate.mul_negligible hu hC hx
  have hr : ∀ᶠ n in l, ‖(C n : ℂ) * x n‖ < 1 := by
    have ht := Negligible.tendsto_zero hu hp
    have he : ∀ᶠ n in l, (C n : ℂ) * x n ∈ Metric.ball 0 1 :=
      ht (Metric.ball_mem_nhds _ zero_lt_one)
    exact he.mono (fun _ hn => by simpa only [Metric.mem_ball, dist_zero_right] using hn)
  apply Negligible.of_pow hu (k := 3)
  apply (Moderate.mul_negligible hu (moderate_const hu 8) hp).of_norm_le
  filter_upwards [h, hr] with n hn hr
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn.1] at hr
  rw [norm_pow, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn.1]
  simpa using hn.2 hr.le

/-- The size needed for the dyadic union bound. -/
def samplingCost (N : ℕ) (M : ℝ) : ℝ := 16 * (N + 1) * (2 * M + 1)

theorem moderate_samplingCost (hu : 0 ≤ g ∧ Tendsto u l atTop)
    {N : ℕ → ℕ} {M : ℕ → ℝ} (hN : Moderate l u g (fun n => (N n : ℂ)))
    (hM : Moderate l u g (fun n => (M n : ℂ))) :
    Moderate l u g (fun n => (samplingCost (N n) (M n) : ℂ)) := by
  simp only [samplingCost, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, Complex.ofReal_one]
  exact Moderate.mul hu (Moderate.mul hu (moderate_const hu 16)
    (Moderate.add hu hN (moderate_one l u g))) (Moderate.add hu
      (Moderate.mul hu (moderate_const hu 2) hM) (moderate_one l u g))

variable {s : ℕ} {I : ℕ → Type*} [∀ n, Fintype (I n)]
  {f d : (n : ℕ) → I n → (Fin (s + 1) → ℝ) → ℂ} {M : ℕ → ℝ}

/-- Negligible values imply negligible derivatives at the chosen
samples. This step does not require an ultrafilter or saturation. -/
theorem exists_precision_samples (hu : 0 ≤ g ∧ Tendsto u l atTop)
    (axes : (n : ℕ) → I n → Fin (s + 1))
    (hN : Moderate l u g (fun n => (Fintype.card (I n) : ℂ)))
    (hM : Moderate l u g (fun n => (M n : ℂ))) (hm : ∀ n, 0 ≤ M n)
    (hc : ∀ n i, ContinuousOn (f n i) (cube (s + 1)))
    (hd : ∀ n i, ContinuousOn (d n i) (cube (s + 1)))
    (hf : ∀ n i z, z ∈ cube s → ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun y => f n i ((axes n i).insertNth y z)) (d n i ((axes n i).insertNth x z))
        (Icc 0 1) x)
    (hl : ∀ n i z, z ∈ cube s → ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖d n i ((axes n i).insertNth y z) - d n i ((axes n i).insertNth x z)‖ ≤
        M n * |y - x|) :
    ∃ z : ℕ → Fin (s + 1) → ℝ, (∀ n, z n ∈ cube (s + 1)) ∧ ∀ x y : ℕ → ℂ,
      (∀ᶠ n in l, ∃ i, x n = f n i (z n) ∧ y n = d n i (z n)) →
        Negligible l u g x → Negligible l u g y := by
  let C := fun n => samplingCost (Fintype.card (I n)) (M n)
  have hp (n) : 0 < C n := by
    have := hm n
    unfold C samplingCost
    positivity
  have hb (n) : 16 * Fintype.card (I n) * (2 * M n + 1) ≤ C n := by
    have := hm n
    unfold C samplingCost
    gcongr
    linarith
  choose z hz htest using fun n =>
    simultaneous_cube (axes n) (hm n) (hp n) (hb n) (hc n) (hd n) (hf n) (hl n)
  refine ⟨z, hz, fun x y hxy hx => negligible_of_cubic hu
    (moderate_samplingCost hu hN hM) ?_ hx⟩
  filter_upwards [hxy] with n hn
  obtain ⟨i, hix, hiy⟩ := hn
  rw [hix, hiy]
  exact ⟨(hp n).le, htest n i⟩

end ZilberPink.Sampling
