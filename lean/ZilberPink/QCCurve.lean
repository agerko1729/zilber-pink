import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A holomorphic curve for testing functions on a polydisk

All coordinates contain the same factor of fastest decay.
The other factors distinguish monomials of the same degree.
-/

namespace ZilberPink.Separation.Curve

open Filter Metric
open scoped Topology

abbrev Point (d : ℕ) := Fin d → ℂ

noncomputable def decay (d : ℕ) (t : ℝ) : ℝ := Real.exp (-t^(d+1))

noncomputable def factors (d : ℕ) (t : ℝ) : Point d := fun i => Real.exp (-t^(i.val+1))

noncomputable def path (d : ℕ) (z : ℂ) : Point d :=
  fun i => Complex.exp (-z^(d+1)-z^(i.val+1))

noncomputable def arc (d : ℕ) (s z : ℂ) : Point d := s • (path d z - 1)

theorem analytic_path (d : ℕ) (z : ℂ) : AnalyticAt ℂ (path d) z :=
  analyticAt_pi_iff.mpr fun i => analyticAt_cexp.comp
    (((analyticAt_id.pow (d+1)).neg).sub (analyticAt_id.pow (i.val+1)))

theorem analytic_arc (d : ℕ) (s z : ℂ) : AnalyticAt ℂ (arc d s) z :=
  (show AnalyticAt ℂ (fun _ : ℂ => s) z from analyticAt_const).smul
    ((analytic_path d z).sub (show AnalyticAt ℂ (fun _ : ℂ => (1 : Point d)) z from analyticAt_const))

@[simp] theorem path_zero (d : ℕ) : path d 0 = 1 := by ext i; simp [path]

@[simp] theorem arc_zero (d : ℕ) (s : ℂ) : arc d s 0 = 0 := by simp [arc]

theorem path_real (d : ℕ) (t : ℝ) : path d t = (decay d t : ℂ) • factors d t := by
  ext i
  simp [path,decay,factors,sub_eq_add_neg,Complex.exp_add,Complex.ofReal_exp]

theorem path_bound (d : ℕ) {t : ℝ} (ht : 0 ≤ t) : ‖path d t‖ ≤ decay d t := by
  rw [path_real,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ decay d t from (Real.exp_pos _).le)]
  apply mul_le_of_le_one_right (Real.exp_pos _).le
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  simp only [factors,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact neg_nonpos.mpr (pow_nonneg ht _)

theorem decay_tendsto (d : ℕ) : Tendsto (decay d) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by omega : d+1 ≠ 0)))

theorem path_tendsto (d : ℕ) : Tendsto (fun t : ℝ => path d t) atTop (𝓝 0) :=
  squeeze_zero_norm' ((eventually_ge_atTop 0).mono (fun _ ht => path_bound d ht)) (decay_tendsto d)

theorem arc_bound (d : ℕ) (s z : ℂ) (h : ‖path d z‖ ≤ 1) : ‖arc d s z‖ ≤ 2 * ‖s‖ := by
  have h₁ : ‖(1 : Point d)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp
  rw [arc,norm_smul,mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_le (path d z) 1]) (norm_nonneg _)

/-- A single open disk about 1 works for every point on the
positive real ray. Multiplying it by each positive real
parameter gives an open sector about the ray. -/
theorem exists_sector (d : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → ∀ w ∈ ball (1 : ℂ) δ,
    ‖path d ((t : ℂ)*w)‖ ≤ 1 := by
  have he : ∀ᶠ w in 𝓝 (1 : ℂ), ∀ j : Fin (d+1), 0 < (w^(j.val+1)).re := by
    refine eventually_all.mpr fun j => ?_
    have h : ContinuousAt (fun w : ℂ => (w^(j.val+1)).re) 1 := by fun_prop
    exact h.eventually_const_lt (by simp)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨δ,hδ,fun t ht w hw => ?_⟩
  have h (j : Fin (d+1)) : 0 ≤ (((t : ℂ)*w)^(j.val+1)).re := by
    rw [mul_pow,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg (pow_nonneg ht _) (hball hw j).le
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  rw [path,Complex.norm_exp,Real.exp_le_one_iff,Complex.sub_re,Complex.neg_re]
  exact sub_nonpos.mpr ((neg_nonpos.mpr (h (Fin.last d))).trans (h i.castSucc))

theorem exists_scale {d : ℕ} {U : Set (Point d)} (hU : U ∈ 𝓝 0) :
    ∃ (s : ℚ) (δ : ℝ), 0 < s ∧ 0 < δ ∧ (s : ℂ) • (-(1 : Point d)) ∈ U ∧
      ∀ t : ℝ, 0 ≤ t → ∀ w ∈ ball (1 : ℂ) δ, arc d s ((t : ℂ)*w) ∈ U := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨s,hs,hs'⟩ := exists_rat_btwn (half_pos hr)
  obtain ⟨δ,hδ,h⟩ := exists_sector d
  have hn : 2 * ‖(s : ℂ)‖ < r := by rw [Complex.norm_ratCast,abs_of_pos hs]; linarith
  refine ⟨s,δ,by exact_mod_cast hs,hδ,hball (mem_ball_zero_iff.mpr ?_),fun t ht w hw =>
    hball (mem_ball_zero_iff.mpr ((arc_bound _ _ _ (h t ht w hw)).trans_lt hn))⟩
  have h₁ : ‖(1 : Point d)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp
  rw [norm_smul,norm_neg]
  exact (mul_le_of_le_one_right (norm_nonneg _) h₁).trans_lt (by linarith [norm_nonneg (s : ℂ)])

end ZilberPink.Separation.Curve
