import ZilberPink.NFPower
import ZilberPink.FAArc

/-!
# A strict maximum test for the power of a positive energy

The real part of a holomorphic square absorbs the
phase-dependent part of the quadratic loss.
-/

namespace ZilberPink.Coordinates.FixedPart

open Filter
open scoped Topology

private theorem phase (y m : ℝ) (z : ℂ) :
    ((4 * y : ℝ) * z - (m : ℂ) * z ^ 2).re = 4 * y * z.re - 2 * m * z.re ^ 2 + m * ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [pow_two, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem surplus {u R m y : ℝ} {z a : ℂ} (hz : z ≠ 0)
    (hu : u = (z * a).re + ‖z‖ ^ 2 * R)
    (h : m * (‖a‖^2 + 4 * R * (z * a).re + 2 * ‖z‖^2 * R^2) < 4 * y * R) :
    ((4 * y : ℝ) * (z * a) - (m : ℂ) * (z * a)^2).re < 4 * y * u - 2 * m * u^2 := by
  rw [phase, hu, norm_mul, mul_pow]
  nlinarith only [mul_lt_mul_of_pos_left h (sq_pos_of_pos (norm_pos_iff.mpr hz))]

theorem no_max_power {e : ℝ} (he : 0 < e) {u : ℂ → ℝ} (hu : ContinuousAt u 0) (h₀ : 0 < u 0)
    {b A : ℂ → ℂ} (hb : AnalyticAt ℂ b 0) (hA : AnalyticAt ℂ A 0) {n : ℕ} (hn : 0 < n)
    {R : ℂ × ℂ → ℝ} (hR : ∀ c : ℂ, ‖c‖ = 1 → ContinuousAt R (0, c))
    (ht : ∀ c : ℂ, ‖c‖ = 1 → (1 + 2 * e) * ‖A 0‖^2 < 4 * u 0 * R (0, c))
    (hex : ∀ᶠ z in 𝓝 0, z ≠ 0 → ∃ c : ℂ, ‖c‖ = 1 ∧
      u z - u 0 = (z^n * A z).re + ‖z^n‖^2 * R (z, c))
    (hm : IsLocalMax (fun z => boundedPower e (u z) + (b z).re) 0) : False := by
  let m := 1 + 2 * e
  let Z := fun z : ℂ => z^n * A z
  have hZ : AnalyticAt ℂ Z 0 := (analyticAt_id.pow n).mul hA
  have hz : Z 0 = 0 := by simp [Z, hn.ne']
  have hf : ∀ᶠ z in 𝓝 0, ∀ c ∈ Metric.sphere (0 : ℂ) 1,
      m * (‖A z‖^2 + 4 * R (z,c) * (Z z).re + 2 * ‖z^n‖^2 * R (z,c)^2) < 4 * u 0 * R (z,c) := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro c hc
    have hc' : ‖c‖ = 1 := by simpa using hc
    have hr := hR c hc'
    have ha : ContinuousAt (fun t : ℂ × ℂ => A t.1) (0,c) := hA.continuousAt.comp_of_eq continuousAt_fst rfl
    have hj : ContinuousAt (fun t : ℂ × ℂ => Z t.1) (0,c) := hZ.continuousAt.comp_of_eq continuousAt_fst rfl
    have hk : ContinuousAt (fun t : ℂ × ℂ => m *
        (‖A t.1‖^2 + 4 * R t * (Z t.1).re + 2 * ‖t.1^n‖^2 * (R t)^2)) (0,c) := by fun_prop
    apply hk.eventually_lt (continuousAt_const.mul hr)
    simpa [hz, hn.ne', m] using ht c hc'
  obtain ⟨d, hd, hq⟩ := quadratic_support he h₀
  let L := fun z : ℂ => ((4 * u 0 : ℝ) : ℂ) * Z z - (m : ℂ) * Z z ^ 2
  have hL : AnalyticAt ℂ L 0 := (analyticAt_const.mul hZ).sub (analyticAt_const.mul (hZ.pow _))
  have hL₀ : L 0 = 0 := by simp [L, hz]
  have hp : AnalyticAt ℂ (fun z => (d : ℂ) * L z + b z) 0 := (analyticAt_const.mul hL).add hb
  apply no_strict_max hp
  filter_upwards [hex, hf, hu.tendsto.eventually hq, hm] with z hx hf hq hm hne
  obtain ⟨c, hc, h⟩ := hx hne
  have hh : (L z).re < 4 * u 0 * (u z - u 0) - 2 * (1 + 2 * e) * (u z - u 0)^2 :=
    surplus (pow_ne_zero _ hne) h (hf c (by simpa using hc))
  have hg := mul_lt_mul_of_pos_left hh hd
  simp only [hL₀, mul_zero, zero_add, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  linarith only [hg, hq, hm]

end ZilberPink.Coordinates.FixedPart
