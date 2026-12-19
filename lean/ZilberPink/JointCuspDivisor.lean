import ZilberPink.JointCuspRegion
import ZilberPink.JointDiskGrowth

/-!
# Controlling all logarithms by one scalar logarithm

On the punctured unit polydisk the product of the coordinates
has modulus bounded by each coordinate modulus. The growth
test therefore applies at every point of the boundary.
-/

namespace ZilberPink.Coordinates.JointCusp

open Set Filter HodgeMinors
open scoped Topology

noncomputable section

variable {k d : ℕ}

def divisor (x : Vec k × Vec d) := ∏ i, x.1 i

theorem analytic_divisor (x : Vec k × Vec d) : AnalyticAt ℂ divisor x :=
  Finset.analyticAt_fun_prod _ fun i _ => analyticAt_pi_iff.mp analyticAt_fst i

theorem divisor_ne {x : Vec k × Vec d} : divisor x ≠ 0 ↔ ∀ i, x.1 i ≠ 0 := by
  simp [divisor,Finset.prod_ne_zero_iff]

theorem log_anti {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (h : ‖u‖ ≤ ‖v‖) :
    (logCoord v).im ≤ (logCoord u).im := by
  rw [← exp_turn_logCoord hu,← exp_turn_logCoord hv,Complex.norm_exp,Complex.norm_exp,Real.exp_le_exp] at h
  simp [turn,Complex.mul_re,Complex.mul_im] at h
  nlinarith only [h,Real.pi_pos]

theorem norm_lifts {x : Vec k × Vec d} (hx : x.1 ∈ PuncturedCube.region k) :
    ‖lifts x.1‖ ≤ 1 + ‖logCoord (divisor x)‖ := by
  have hn : divisor x ≠ 0 := divisor_ne.mpr fun i => (hx i).1
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have he : ‖divisor x‖ ≤ ‖x.1 i‖ := by
    unfold divisor
    rw [norm_prod,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => (hx j).2.le))
  have hh := (log_anti hn (hx i).1 he).trans (Complex.im_le_norm _)
  have hz : 0 < (logCoord (x.1 i)).im := lifts_upper hx i
  refine (Complex.norm_le_abs_re_add_abs_im (logCoord (x.1 i))).trans ?_
  rw [abs_of_pos hz]
  exact add_le_add (logCoord_re _) hh

theorem ordinary_near : ∀ᶠ x in 𝓝 (0:Vec k × Vec d), divisor x ≠ 0 →
    x.1 ∈ PuncturedCube.region k ∧ x.2 ∈ Metric.ball 0 (1/2) ∧ ∀ i, 1 ≤ (lifts x.1 i).im := by
  have hh := eventually_nhdsWithin_iff.mp (logCoord_im.eventually (eventually_ge_atTop 1))
  have ht : ∀ᶠ x in 𝓝 (0:Vec k × Vec d), ∀ i, x.1 i ≠ 0 → 1 ≤ (lifts x.1 i).im := by
    refine eventually_all.mpr fun i => ?_
    have he : Tendsto (fun t : Vec k × Vec d => t.1 i) (𝓝 0) (𝓝 0) := ((continuous_apply i).comp continuous_fst).tendsto 0
    exact he.eventually hh
  filter_upwards [ht,Metric.ball_mem_nhds (0:Vec k × Vec d) (show (0:ℝ)<1/2 by norm_num)] with x ht hx hn
  obtain ⟨hx,hy⟩ := max_lt_iff.mp (mem_ball_zero_iff.mp hx)
  have hi := divisor_ne.mp hn
  exact ⟨fun i => ⟨hi i,((norm_le_pi_norm _ i).trans_lt hx).trans (by norm_num)⟩,
    mem_ball_zero_iff.mpr hy,fun i => ht _ (hi i)⟩

private theorem small (C : ℝ) (d m : ℕ) :
    ContinuousAt (fun t : ℂ => (C * ‖logCoord t‖^d)^m * ‖t‖) 0 := by
  have hL : LogPolynomial.Growth (𝓝[≠] (0:ℂ)) id logCoord :=
    logCoord_growth (t := id) nhdsWithin_le_nhds self_mem_nhdsWithin
  rw [continuousAt_iff_punctured_nhds]
  simp only [norm_zero,mul_zero]
  have hu := (hL.small (d*m)).norm.const_mul (C^m)
  simp only [id_eq,norm_mul,norm_pow,norm_zero,mul_zero] at hu
  refine hu.congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [pow_mul,mul_pow]
  ring

theorem continuousAt_divisor_power {x : Vec k × Vec d} (hx : divisor x = 0) (C : ℝ) (b m : ℕ) :
    ContinuousAt (fun t => (C * ‖logCoord (divisor t)‖^b)^m * ‖divisor t‖) x :=
  (small C b m).comp_of_eq (analytic_divisor x).continuousAt hx

end
end ZilberPink.Coordinates.JointCusp
