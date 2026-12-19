import ZilberPink.WallPlotParallel
import ZilberPink.WallPlotRegion
import ZilberPink.ABMLift

/-! # Several punctured parameters and ordinary transverse coordinates -/

namespace ZilberPink.Coordinates.JointCusp

open Set Filter WeightEstimate HodgeMinors HalfplaneProduct
open scoped Topology

noncomputable section

variable {k d : ℕ}

def region (k d : ℕ) : Set (Vec k × Vec d) := upper k ×ˢ Metric.ball 0 1

theorem isOpen_region : IsOpen (region k d) := (isOpen_upper k).prod Metric.isOpen_ball

def base (k d : ℕ) : region k d := ⟨(fun _ => Complex.I,0),fun _ => by simp,Metric.mem_ball_self zero_lt_one⟩

instance : LocPathConnectedSpace (region k d) := isOpen_region.locPathConnectedSpace

instance : ContractibleSpace (region k d) :=
  ((convex_upper k).prod (convex_ball _ _)).contractibleSpace ⟨_,(base k d).property⟩

def down (z : Vec k) : Vec k := fun i => Complex.exp (turn*z i)

def lifts (t : Vec k) : Vec k := fun i => logCoord (t i)

theorem analytic_down (z : Vec k) : AnalyticAt ℂ down z :=
  analyticAt_pi_iff.mpr fun i => analyticAt_cexp.comp (analyticAt_const.fun_mul (analyticAt_pi_iff.mp analyticAt_id i))

theorem down_mem {z : Vec k} (hz : z ∈ upper k) : down z ∈ PuncturedCube.region k :=
  fun i => ⟨Complex.exp_ne_zero _,(max_lt_iff.mp (WallPlot.down_mem (x := (z i,(0:Vec 0)))
    ⟨hz i,Metric.mem_ball_self zero_lt_one⟩).1).1⟩

theorem down_lifts {t : Vec k} (ht : ∀ i, t i ≠ 0) : down (lifts t) = t :=
  funext fun i => exp_turn_logCoord (ht i)

theorem lifts_upper {t : Vec k} (ht : t ∈ PuncturedCube.region k) : lifts t ∈ upper k := by
  intro i
  apply upper_of_exp
  change ‖down (lifts t) i‖ < 1
  rw [down_lifts (fun i => (ht i).1)]
  exact (ht i).2

theorem shift_mem {z : Vec k} (hz : z ∈ upper k) (i : Fin k) {u : ℂ} (hu : u.im = 0) :
    z + Pi.single i u ∈ upper k := by
  intro j
  by_cases h : j = i <;> simpa [h,hu] using hz j

def deck (i : Fin k) (d : ℕ) : C(region k d,region k d) where
  toFun x := ⟨(x.1.1 + Pi.single i 1,x.1.2), shift_mem x.2.1 i Complex.one_im,x.2.2⟩
  continuous_toFun := by fun_prop

theorem down_shift (z : Vec k) (i : Fin k) : down (z + Pi.single i 1) = down z := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [down,Pi.add_apply,Pi.single_eq_same,mul_add,mul_one,Complex.exp_add,turn,Complex.exp_two_pi_mul_I,mul_one]
  simp [down,h]

theorem update_shift (z : Vec k) (i : Fin k) (t u : ℂ) :
    Function.update z i (t+u) = Function.update z i t + Pi.single i u := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  simp [h]

theorem analytic_update (z : Vec k) (i : Fin k) (t : ℂ) : AnalyticAt ℂ (Function.update z i) t := by
  refine analyticAt_pi_iff.mpr fun j => ?_
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    exact analyticAt_id
  simpa only [Function.update_of_ne h] using (analyticAt_const : AnalyticAt ℂ (fun _ => z j) t)

end
end ZilberPink.Coordinates.JointCusp
