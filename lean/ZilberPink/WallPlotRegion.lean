import ZilberPink.WallPlotShift
import ZilberPink.WallPlotSource

/-! # The logarithmic chart of a smooth divisor -/

namespace ZilberPink.Coordinates.WallPlot

open Set Filter HodgeMinors
open scoped Topology

noncomputable section

variable {d : ℕ}

def upper (d : ℕ) : Set (ℂ × Vec d) := {z : ℂ | 0 < z.im} ×ˢ Metric.ball 0 1

theorem isOpen_upper : IsOpen (upper d) := (isOpen_lt continuous_const Complex.continuous_im).prod Metric.isOpen_ball

def base (d : ℕ) : upper d := ⟨(Complex.I,0), by simp [upper]⟩

instance : LocPathConnectedSpace (upper d) := isOpen_upper.locPathConnectedSpace

instance : ContractibleSpace (upper d) :=
  ((convex_halfSpace_im_gt 0).prod (convex_ball _ _)).contractibleSpace ⟨_,(base d).2⟩

def down (x : ℂ × Vec d) := (Complex.exp (turn*x.1),x.2)

theorem analytic_down (x : ℂ × Vec d) : AnalyticAt ℂ down x :=
  (analyticAt_cexp.comp (analyticAt_const.fun_mul analyticAt_fst)).prod analyticAt_snd

theorem down_mem {x : ℂ × Vec d} (hx : x ∈ upper d) : ‖down x‖ < 1 ∧ (down x).1 ≠ 0 := by
  refine ⟨max_lt ?_ (mem_ball_zero_iff.mp hx.2),Complex.exp_ne_zero _⟩
  change ‖Complex.exp (turn*x.1)‖ < 1
  rw [Complex.norm_exp,Real.exp_lt_one_iff]
  have hi : 0 < x.1.im := hx.1
  simp [turn,Complex.mul_re,Complex.mul_im]
  nlinarith only [hi,Real.pi_pos]

def deck (d : ℕ) : C(upper d, upper d) where
  toFun x := ⟨(x.1.1+1,x.1.2),by simpa only [upper,mem_prod,mem_setOf_eq,Complex.add_im,Complex.one_im,add_zero] using x.2⟩
  continuous_toFun := by fun_prop

theorem down_deck (x : upper d) : down (deck d x).val = down x.val := by
  change (Complex.exp (turn*(x.val.1+1)),x.val.2) = _
  rw [mul_add,mul_one,Complex.exp_add,turn,Complex.exp_two_pi_mul_I,mul_one]
  rfl

def scale (m : ℕ) (x : ℂ × Vec d) : ℂ × Vec d := ((m:ℂ)*x.1,x.2)

theorem analytic_scale (m : ℕ) (x : ℂ × Vec d) : AnalyticAt ℂ (scale m) x :=
  (analyticAt_const.fun_mul analyticAt_fst).prod analyticAt_snd

theorem im_pos {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : 0 < z.im) : 0 < ((m:ℂ)*z).im := by
  simp only [Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,add_zero]
  exact mul_pos (Nat.cast_pos.mpr hm) hz

theorem down_scale (m : ℕ) {t : ℂ} (ht : t ≠ 0) (y : Vec d) :
    down (scale m (logCoord t,y)) = (t^m,y) := by
  unfold down scale
  dsimp only
  rw [mul_left_comm,Complex.exp_nat_mul,exp_turn_logCoord ht]

end
end ZilberPink.Coordinates.WallPlot
