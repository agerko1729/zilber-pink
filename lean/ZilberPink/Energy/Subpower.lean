import ZilberPink.Energy.Lifting
import Mathlib.Analysis.Asymptotics.Defs

/-!
# The subpower sequence in §3.3

Apply the explicit criterion to every sufficiently large precision. This
avoids a separate asymptotic estimate for fourth-root cutoffs. All constants,
including the bounds on the energy interval, are independent of the index.
-/

namespace ZilberPink.Energy

open Filter Asymptotics

/-- A fixed polynomial bound in `D` is eventually strictly smaller than
the precision if `log D = o(log m)`. -/
theorem subpower_eventually {ι : Type*} {l : Filter ι} {m D : ι → ℝ}
    (hm : Tendsto m l atTop) (hD : ∀ᶠ i in l, 1 ≤ D i)
    (ho : (fun i => Real.log (D i)) =o[l] (fun i => Real.log (m i)))
    (C : ℝ) (hC : 0 < C) (n : ℕ) :
    ∀ᶠ i in l, C * D i ^ n < m i := by
  have he : 0 < (2 * ((n : ℝ) + 1))⁻¹ := by positivity
  filter_upwards [hD, ho.bound he, hm.eventually (eventually_gt_atTop 1),
    hm.eventually (eventually_gt_atTop (C ^ 2))] with i hDi he' hmi hCi
  have hD0 : 0 < D i := by linarith
  have hm0 : 0 < m i := by linarith
  have hlogD := Real.log_nonneg hDi
  have hlogm := Real.log_nonneg hmi.le
  simp only [Real.norm_eq_abs, abs_of_nonneg hlogD, abs_of_nonneg hlogm] at he'
  rw [inv_mul_eq_div] at he'
  have hu := (le_div_iff₀ (by positivity : 0 < 2 * ((n : ℝ) + 1))).1 he'
  have hv := Real.log_lt_log (sq_pos_of_pos hC) hCi
  rw [Real.log_pow, Nat.cast_ofNat] at hv
  apply (Real.log_lt_log_iff (by positivity) hm0).1
  rw [Real.log_mul hC.ne' (pow_ne_zero _ hD0.ne'), Real.log_pow]
  linarith

/-- Common polynomial bound for the four growing entries of the data.
The degree here includes the reduced-orbit cover. -/
structure BoundedBy (b : Parameters) (P lo hi : ℝ) : Prop where
  d : b.d ≤ P
  p : b.p ≤ P
  K : b.K ≤ P
  h : b.h ≤ P
  lower : lo ≤ b.E
  upper : b.E ≤ hi

theorem Constants.precision_pos (c : Constants) : 0 < c.precision := by
  have ht := c.trace_pos
  have hc : 0 < c.multiplier := zero_lt_one.trans_le (le_max_left _ _)
  unfold Constants.precision
  positivity

/-- A coarse polynomial majorant suffices. The exponent 17 uses
`√X ≤ X` and the degree 8 of the three geometric factors of `X`. -/
theorem precision_le_polynomial (c : Constants) (b : Parameters)
    {P lo hi : ℝ} (hlo : 0 < lo) (hb : BoundedBy b P lo hi) :
    c.precision * b.h * b.X * Real.sqrt b.X ≤
      c.precision * ((1 + 4 * hi) ^ 3 / lo) ^ 2 * P ^ 17 := by
  have hd := b.hd
  have hp := b.hp
  have hK := b.hK
  have hh := b.hh
  have hE := b.hE
  have hc := c.precision_pos
  have hX := b.X_one_le
  obtain ⟨hd', hp', hK', hh', hE', hE''⟩ := hb
  have hP : 0 < P := by linarith
  have hhi : 0 < hi := by linarith
  let M := (1 + 4 * hi) ^ 3 / lo
  have hM : 0 < M := by unfold M; positivity
  have hx : b.X ≤ P ^ 8 * M := by
    rw [b.X_formula]
    calc
      _ ≤ P ^ 3 * P ^ 3 * P ^ 2 * (1 + 4 * hi) ^ 3 / lo := by gcongr
      _ = _ := by unfold M; ring
  have hr : Real.sqrt b.X ≤ b.X := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  calc
    _ ≤ c.precision * P * (P ^ 8 * M) * (P ^ 8 * M) := by
      have hr' := hr.trans hx
      gcongr
    _ = _ := by unfold M; ring

/-- Uniform polynomial bounds on the degree, height and base complexity,
with the starting energy in a compact positive interval, imply the
single-family precision test eventually. -/
theorem eventual_precision {ι : Type*} {l : Filter ι} {m D : ι → ℝ}
    (c : Constants) {b : ι → Parameters} {C lo hi : ℝ} {n : ℕ}
    (hm : Tendsto m l atTop) (hD : ∀ᶠ i in l, 1 ≤ D i)
    (ho : (fun i => Real.log (D i)) =o[l] (fun i => Real.log (m i)))
    (hC : 0 < C) (hlo : 0 < lo) (hhi : lo ≤ hi)
    (hb : ∀ᶠ i in l, BoundedBy (b i) (C * D i ^ n) lo hi) :
    ∀ᶠ i in l, c.precision * (b i).h * (b i).X * Real.sqrt (b i).X < m i := by
  have hc := c.precision_pos
  have hhi0 := hlo.trans_le hhi
  let F := c.precision * ((1 + 4 * hi) ^ 3 / lo) ^ 2 * C ^ 17
  have hF : 0 < F := by unfold F; positivity
  filter_upwards [hb, subpower_eventually hm hD ho F hF (n * 17)] with i hb' hm'
  calc
    _ ≤ _ := precision_le_polynomial c (b i) hlo hb'
    _ = F * D i ^ (n * 17) := by rw [mul_pow, pow_mul]; unfold F; ring
    _ < _ := hm'

/-- The asymptotic stabilizer and orbit conclusions of §3.3 conditional on
the geometric path and mass estimates. The groups and both actions are
allowed to vary with the index. -/
theorem eventual_lifting {ι : Type*} {l : Filter ι} {m D : ι → ℝ}
    {G V W : ι → Type*} [∀ i, Group (G i)] [∀ i, MulAction (G i) (V i)]
    [∀ i, MulAction (G i) (W i)]
    {S : (i : ι) → Set (G i)} {x : (i : ι) → V i} {y : (i : ι) → W i}
    {c : Constants} {b : ι → Parameters} {C lo hi : ℝ} {n : ℕ}
    (hm : Tendsto m l atTop) (hD : ∀ᶠ i in l, 1 ≤ D i)
    (ho : (fun i => Real.log (D i)) =o[l] (fun i => Real.log (m i)))
    (hC : 0 < C) (hlo : 0 < lo) (hhi : lo ≤ hi)
    (hb : ∀ᶠ i in l, BoundedBy (b i) (C * D i ^ n) lo hi)
    (hy : ∀ᶠ i in l, (MulAction.orbit (G i) (y i)).Finite)
    (hpath : ∀ᶠ i in l,
      PathEstimates c (b i) (m i) (S i) (MulAction.stabilizer (G i) (y i)) (x i)) :
    ∀ᶠ i in l, MulAction.stabilizer (G i) (y i) ≤ MulAction.stabilizer (G i) (x i) ∧
      (MulAction.orbit (G i) (x i)).Finite ∧
      (MulAction.orbit (G i) (x i)).ncard ≤ (MulAction.orbit (G i) (y i)).ncard := by
  filter_upwards [hy, hpath, eventual_precision c hm hD ho hC hlo hhi hb] with i hy' hs hm'
  exact lifting_of_precision hy' hs hm'

end ZilberPink.Energy
