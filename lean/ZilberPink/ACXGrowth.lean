import ZilberPink.ACXRadial
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Polynomial growth from a logarithmic derivative bound

The estimates are uniform around each puncture and at infinity.
The target may be any normed complex vector space.
-/

namespace ZilberPink.Fuchsian

open Set Metric Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {p : ℂ}

/-- A derivative estimate on a deleted neighborhood. -/
def LogBoundAt (f : ℂ → E) (p : ℂ) : Prop :=
  ∃ K : ℝ, ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ f z ∧ ‖z-p‖ * ‖deriv f z‖ ≤ K * ‖f z‖

def LogBoundInfinity (f : ℂ → E) : Prop :=
  ∃ K R : ℝ, ∀ z, R ≤ ‖z‖ → DifferentiableAt ℂ f z ∧ ‖z‖ * ‖deriv f z‖ ≤ K * ‖f z‖

omit [NormedSpace ℂ E] in
private theorem sphere_bound {R : ℝ} (h : ∀ z, ‖z-p‖ = R → ContinuousAt f z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖z-p‖ = R → ‖f z‖ ≤ C := by
  have he (z : ℂ) : z ∈ sphere p R ↔ ‖z-p‖ = R := by rw [mem_sphere,dist_eq_norm]
  obtain ⟨C,hC⟩ := (isCompact_sphere p R).bddAbove_image
    (show ContinuousOn (fun z => ‖f z‖) (sphere p R) from fun z hz =>
      (h z ((he z).mp hz)).norm.continuousWithinAt)
  exact ⟨max 0 C,le_max_left _ _,fun z hz => (hC ⟨z,(he z).mpr hz,rfl⟩).trans (le_max_right _ _)⟩

theorem LogBoundAt.power_bound (h : LogBoundAt f p) :
    ∃ N : ℕ, ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] p, ‖z-p‖ ^ N * ‖f z‖ ≤ C := by
  obtain ⟨K,h⟩ := h
  obtain ⟨N,hN⟩ := exists_nat_ge K
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  let R := δ/2
  have hr : 0 < R := by positivity
  have hl : R < δ := by dsimp [R]; linarith
  have hg (z) (h₀ : 0 < ‖z-p‖) (hz : ‖z-p‖ ≤ R) :
      DifferentiableAt ℂ f z ∧ ‖z-p‖ * ‖deriv f z‖ ≤ (N : ℝ) * ‖f z‖ := by
    have he := hball (show z ∈ ball p δ by rw [mem_ball,dist_eq_norm]; exact hz.trans_lt hl)
      (sub_ne_zero.mp (norm_pos_iff.mp h₀))
    exact ⟨he.1,he.2.trans (mul_le_mul_of_nonneg_right hN (norm_nonneg _))⟩
  obtain ⟨C,_,hC⟩ := sphere_bound (fun z (hz : ‖z-p‖ = R) => (hg z (hz.symm ▸ hr) hz.le).1.continuousAt)
  refine ⟨N,C * R^N,eventually_nhdsWithin_iff.mpr ?_⟩
  filter_upwards [ball_mem_nhds p hr] with z hz hn
  have hv : 0 < ‖z-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hv' : ‖z-p‖ ≤ R := by rw [mem_ball,dist_eq_norm] at hz; exact hz.le
  let T := Real.log (R / ‖z-p‖)
  have ht : 0 ≤ T := Real.log_nonneg ((le_div_iff₀ hv).mpr (by simpa using hv'))
  have he : Real.exp T = R / ‖z-p‖ := Real.exp_log (div_pos hr hv)
  have hh (a : ℝ) : ‖(p + Real.exp a • (z-p)) - p‖ = Real.exp a * ‖z-p‖ := by
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  have hr' : ‖(p + Real.exp T • (z-p)) - p‖ = R := by rw [hh,he,div_mul_cancel₀ _ hv.ne']
  have hm := radial_bound (p := p) (v := z-p) (T := T) (K := N) (f := f) fun t hx => by
    apply hg
    · rw [hh]; positivity
    rw [← hr',hh,hh]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith only [ht,hx.1])) hv.le
  rw [show p + (z-p) = z by ring,abs_of_nonneg ht,Real.exp_nat_mul] at hm
  have hb := hm.trans (mul_le_mul_of_nonneg_right (hC _ hr') (by positivity))
  rw [he,div_pow] at hb
  rw [← mul_div_assoc,le_div_iff₀ (pow_pos hv N),mul_comm ‖f z‖] at hb
  exact hb

theorem LogBoundInfinity.power_bound (h : LogBoundInfinity f) :
    ∃ N : ℕ, ∃ C R : ℝ, 0 ≤ C ∧ ∀ z, R ≤ ‖z‖ → ‖f z‖ ≤ C * ‖z‖ ^ N := by
  obtain ⟨K,B,h⟩ := h
  obtain ⟨N,hN⟩ := exists_nat_ge K
  let R := max 1 B
  have hr : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hg (z : ℂ) (hz : R ≤ ‖z‖) :
      DifferentiableAt ℂ f z ∧ ‖z‖ * ‖deriv f z‖ ≤ (N:ℝ) * ‖f z‖ := by
    have hh := h z ((le_max_right _ _).trans hz)
    exact ⟨hh.1,hh.2.trans (mul_le_mul_of_nonneg_right hN (norm_nonneg _))⟩
  obtain ⟨C,hC,hb⟩ := sphere_bound (p := 0) (R := R) (f := f) fun z hz =>
    (hg z (by rw [sub_zero] at hz; exact hz.ge)).1.continuousAt
  refine ⟨N,C / R^N,R,by positivity,fun z hz => ?_⟩
  have hv : 0 < ‖z‖ := hr.trans_le hz
  let T := Real.log (R / ‖z‖)
  have ht : T ≤ 0 := Real.log_nonpos (div_pos hr hv).le ((div_le_iff₀ hv).mpr (by simpa using hz))
  have he : Real.exp T = R / ‖z‖ := Real.exp_log (div_pos hr hv)
  have hh (a : ℝ) : ‖Real.exp a • z‖ = Real.exp a * ‖z‖ := by
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  have hr' : ‖Real.exp T • z‖ = R := by rw [hh,he,div_mul_cancel₀ _ hv.ne']
  have hm := radial_bound (p := 0) (v := z) (T := T) (K := N) (f := f) fun t hx => by
    simp only [zero_add,sub_zero]
    apply hg
    rw [← hr',hh,hh]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith only [ht,hx.1])) hv.le
  simp only [zero_add,abs_of_nonpos ht,Real.exp_nat_mul,Real.exp_neg,he,inv_div,div_pow] at hm
  have ha := hb (Real.exp T • z) (by rw [sub_zero,hr'])
  rw [he] at ha
  calc
    _ ≤ C * (‖z‖^N / R^N) := hm.trans (mul_le_mul_of_nonneg_right ha (by positivity))
    _ = _ := by ring

end ZilberPink.Fuchsian
