import ZilberPink.YUGrid
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Logarithm coordinates and discrete periods

The exponential normalized by a full turn has integer
periods and admits local analytic logarithms centered
at any lift. Every integer translation is realized by
a loop in the product of punctured lines.
-/

namespace ZilberPink.PairedFlags.Logarithm

open Set Filter Coordinates
open scoped Topology

variable {d : ℕ}

noncomputable def turn : ℂ := 2 * (Real.pi : ℂ) * Complex.I

theorem turn_ne : turn ≠ 0 := by
  unfold turn
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

def torus (d : ℕ) : Set (Vec d) := {v | ∀ i, v i ≠ 0}

noncomputable def project (x : Vec d) : Vec d := fun i => Complex.exp (x i * turn)

theorem project_mem (x : Vec d) : project x ∈ torus d := fun _ => Complex.exp_ne_zero _

theorem project_analyticAt (x : Vec d) : AnalyticAt ℂ project x :=
  analyticAt_pi_iff.mpr fun i => analyticAt_cexp.comp
    ((analyticAt_pi_iff.mp analyticAt_id i).fun_mul analyticAt_const)

theorem project_range : range (project (d := d)) = torus d := by
  refine Subset.antisymm (by rintro _ ⟨x,rfl⟩; exact project_mem x) fun v hv => ?_
  refine ⟨fun i => Complex.log (v i) / turn, funext fun i => ?_⟩
  change Complex.exp (Complex.log (v i) / turn * turn) = v i
  rw [div_mul_cancel₀ _ turn_ne,Complex.exp_log (hv i)]

theorem project_eq_iff (x y : Vec d) : project x = project y ↔ x - y ∈ integerGrid d := by
  constructor
  · intro h i _
    obtain ⟨a,ha⟩ := Complex.exp_eq_exp_iff_exists_int.mp (congrFun h i)
    change x i * turn = y i * turn + a * turn at ha
    refine ⟨a,?_⟩
    change (a : ℂ) = x i - y i
    apply mul_right_cancel₀ turn_ne
    rw [sub_mul,ha,add_sub_cancel_left]
  intro h
  funext i
  obtain ⟨a,ha⟩ := h i (mem_univ i)
  change (a : ℂ) = x i - y i at ha
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨a,?_⟩
  change x i * turn = y i * turn + a * turn
  rw [ha,sub_mul]
  abel

noncomputable def branch (x w : Vec d) : Vec d :=
  fun i => x i + Complex.log (w i / project x i) / turn

theorem branch_center (x : Vec d) : branch x (project x) = x := by
  funext i
  simp only [branch,div_self (project_mem x i),Complex.log_one,zero_div,add_zero]

theorem branch_analyticAt (x : Vec d) : AnalyticAt ℂ (branch x) (project x) := by
  apply analyticAt_pi_iff.mpr
  intro i
  have h : AnalyticAt ℂ (fun w : Vec d => w i / project x i) (project x) :=
    (analyticAt_pi_iff.mp analyticAt_id i).div analyticAt_const (project_mem x i)
  exact analyticAt_const.add (((analyticAt_clog Complex.one_mem_slitPlane).comp_of_eq
    h (div_self (project_mem x i))).div analyticAt_const turn_ne)

theorem project_branch (x : Vec d) {w : Vec d} (hw : w ∈ torus d) : project (branch x w) = w := by
  funext i
  change Complex.exp ((x i + Complex.log (w i / project x i) / turn) * turn) = _
  rw [add_mul,div_mul_cancel₀ _ turn_ne,Complex.exp_add,Complex.exp_log (div_ne_zero (hw i) (project_mem x i))]
  exact mul_div_cancel₀ _ (project_mem x i)

theorem branch_project_near (x : Vec d) : ∀ᶠ y in 𝓝 x, branch x (project y) = y := by
  simp only [funext_iff,eventually_all]
  intro i
  have hc : ContinuousAt (fun y : Vec d => ((y i - x i) * turn).im) x :=
    Complex.continuous_im.continuousAt.comp (((continuous_apply i).continuousAt.sub continuousAt_const).mul
      continuousAt_const)
  have hj : ∀ᶠ y in 𝓝 x, ((y i - x i) * turn).im ∈ Ioo (-Real.pi) Real.pi :=
    hc.eventually (IsOpen.mem_nhds isOpen_Ioo (by simpa using Real.pi_pos))
  filter_upwards [hj] with y hy
  change x i + Complex.log (Complex.exp (y i * turn) / Complex.exp (x i * turn)) / turn = y i
  rw [← Complex.exp_sub,← sub_mul,Complex.log_exp hy.1 hy.2.le,mul_div_cancel_right₀ _ turn_ne]
  abel

theorem exists_loop (x : Vec d) {t : Vec d} (ht : t ∈ integerGrid d) :
    ∃ (γ : Path x (x+t)) (δ : Path (project x) (project x)),
      ∀ s, δ s ∈ torus d ∧ δ s = project (γ s) := by
  let γ := PathConnectedSpace.somePath x (x+t)
  have h : project (x+t) = project x := (project_eq_iff _ _).mpr (by rwa [add_sub_cancel_left])
  let δ : Path (project x) (project x) := {
    toFun := project ∘ γ
    continuous_toFun := (continuous_iff_continuousAt.mpr fun y => (project_analyticAt y).continuousAt).comp γ.continuous
    source' := by rw [Function.comp_apply,γ.source]
    target' := by rw [Function.comp_apply,γ.target,h] }
  exact ⟨γ,δ,fun s => ⟨project_mem _,rfl⟩⟩

end ZilberPink.PairedFlags.Logarithm
