import ZilberPink.PeriodCornerConnected

/-!
# A change of scale and origin inside a polydisk
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ArcResolution

def around (x : Vec n) (r : ℝ) (t : Vec n) := x + (r:ℂ) • t
def back (x : Vec n) (r : ℝ) (t : Vec n) := (r:ℂ)⁻¹ • (t-x)

theorem analytic_around (x t : Vec n) (r : ℝ) : AnalyticAt ℂ (around x r) t :=
  analyticAt_pi_iff.mpr fun i => analyticAt_const.add (analyticAt_const.mul (analyticAt_pi_iff.mp analyticAt_id i))

theorem analytic_back (x t : Vec n) (r : ℝ) : AnalyticAt ℂ (back x r) t :=
  analyticAt_pi_iff.mpr fun i => analyticAt_const.mul ((analyticAt_pi_iff.mp analyticAt_id i).sub analyticAt_const)

@[simp] theorem around_zero (x : Vec n) (r : ℝ) : around x r 0 = x := by simp [around]
@[simp] theorem back_self (x : Vec n) (r : ℝ) : back x r x = 0 := by simp [back]
theorem around_back (x t : Vec n) {r : ℝ} (hr : 0 < r) : around x r (back x r t) = t := by
  simp [around,back,Complex.ofReal_ne_zero.mpr hr.ne']

theorem exists_around {I : Set (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    ∃ r : ℝ, 0 < r ∧ MapsTo (around x r) (box univ) (box I) := by
  have hi : ∀ᶠ v in 𝓝 x, ∀ i, x i ≠ 0 → v i ≠ 0 := eventually_all.mpr (by
    intro i
    by_cases h : x i = 0
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    exact ((continuous_apply i).continuousAt.eventually_ne h).mono fun _ he _ => he)
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp ((Metric.isOpen_ball.eventually_mem hx).and hi)
  refine ⟨r,hr,fun t ht => ?_⟩
  have hs : around x r t ∈ Metric.ball x r := by
    rw [Metric.mem_ball,dist_eq_norm,around,add_sub_cancel_left,norm_smul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hr]
    simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp ht.1) hr
  refine ⟨(hh hs).1,fun i _ => ?_⟩
  by_cases h : x i = 0
  · simpa [around,h] using mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (ht.2 i (mem_univ _))
  exact (hh hs).2 i h

end ArcResolution
end
end ZilberPink.Coordinates
