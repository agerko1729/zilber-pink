import ZilberPink.NodeHeckeForms
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Identifying the Legendre invariant with a modular-form quotient

Both functions have the same principal part. Their difference
is constant by level-one invariance. The elliptic point i
determines the constant.
-/

namespace ZilberPink.Legendre.CM.Node

open Function Set Filter
open scoped Topology
noncomputable section

open UpperHalfPlane MatrixGroups ModularForm

theorem analytic_dslope {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) : AnalyticAt ℂ (dslope f 0) 0 := by
  let U := {z | AnalyticAt ℂ f z}
  have hu : U ∈ 𝓝 (0 : ℂ) := hf.eventually_analyticAt
  exact ((Complex.differentiableOn_dslope hu).mpr (fun _ h => h.differentiableAt.differentiableWithinAt)).analyticAt hu

def unit := dslope discQ 0

theorem unit_zero : unit 0 = 1 := by rw [unit,dslope_same,discQ_deriv]

theorem unit_analytic : AnalyticAt ℂ unit 0 := analytic_dslope discQ_analytic

theorem disc_eq {z : ℂ} (hz : 0 < z.im) : disc z = q z * unit (q z) := by
  rw [disc,lift_q _ hz]
  simpa only [sub_zero,discQ_zero,smul_eq_mul] using (sub_smul_dslope discQ 0 (q z)).symm

theorem eisen_eq {z : ℂ} (hz : 0 < z.im) : eisen z = eisenQ (q z) := lift_q E₆ hz

def ratio (z : ℂ) := eisen z ^ 2 / disc z

theorem modular_ratio : Modular ratio := by
  refine modular_of_action (fun z hz => ((lift_analytic E₆ hz).pow 2).div
    (lift_analytic CuspForm.discriminant hz) (disc_ne hz)) ?_
  intro g z hz
  have hg : 0 < (g : MatZ).det := by rw [g.property]; exact zero_lt_one
  rw [ratio,ratio,disc_action g hz,eisen_action g hz,mul_pow,← pow_mul]
  exact mul_div_mul_left _ _ (pow_ne_zero 12 (row_ne hg hz))

theorem eisen_I : eisen Complex.I = 0 := by
  have he := eisen_action ModularGroup.S (z:=Complex.I) (by simp)
  have h₁ : frac ModularGroup.S Complex.I = Complex.I := by simp [frac,row,ModularGroup.S,neg_div]
  have h₂ : row ModularGroup.S Complex.I 1 = Complex.I := by simp [row,ModularGroup.S]
  rw [h₁,h₂,show Complex.I^6 = -1 by rw [show 6=2*3 by decide,pow_mul,Complex.I_sq]; norm_num] at he
  linear_combination he / 2

theorem ratio_limit : ∃ c : ℂ, Tendsto (fun z => ratio z - Delta.mainPart z) cusp (𝓝 c) := by
  let f := fun t : ℂ => eisenQ t ^ 2 / unit t
  have h₀ : f 0 = 1 := by simp [f,eisenQ_zero,unit_zero]
  have ha : AnalyticAt ℂ f 0 := (eisenQ_analytic.pow 2).div unit_analytic (by rw [unit_zero]; exact one_ne_zero)
  refine ⟨dslope f 0 0,((analytic_dslope ha).continuousAt.tendsto.comp q_limit).congr' ?_⟩
  filter_upwards [cusp_pos] with z hz
  have he : q z * (dslope f 0 ∘ q) z = f (q z) - 1 := by
    simpa only [sub_zero,h₀,smul_eq_mul,comp_apply] using sub_smul_dslope f 0 (q z)
  have hm : Delta.mainPart z = (q z)⁻¹ := by
    unfold Delta.mainPart q
    rw [← Delta.Q_pow Nat.zero_lt_one,pow_one]
  have hu : unit (q z) ≠ 0 := by
    intro hn
    apply disc_ne hz
    rw [disc_eq hz,hn,mul_zero]
  rw [ratio,hm,eisen_eq hz,disc_eq hz]
  dsimp only [f] at he
  have hn := q_ne z
  field_simp at he ⊢
  linear_combination he

theorem ratio_eq {z : ℂ} (hz : 0 < z.im) : ratio z = Delta.J z - 960 := by
  obtain ⟨c,hc⟩ := ratio_limit
  obtain ⟨b,hb⟩ := Delta.remainder_limit
  have ht : Tendsto (fun t => ratio t - Delta.J t) cusp (𝓝 (c-b)) := by
    simpa only [sub_sub_sub_cancel_right] using hc.sub hb
  have hm : Modular (fun t => ratio t - Delta.J t) :=
    ⟨fun t h => (modular_ratio.analytic t h).sub (Delta.modular_J.analytic t h),
      fun t h => congrArg₂ (· - ·) (modular_ratio.inv t h) (Delta.modular_J.inv t h),
      fun t h => congrArg₂ (· - ·) (modular_ratio.shift t h) (Delta.modular_J.shift t h)⟩
  have he := (hm.constant ht z hz).trans (hm.constant ht Complex.I (by simp)).symm
  change ratio z - Delta.J z = eisen Complex.I ^ 2 / disc Complex.I - Delta.J Complex.I at he
  rw [eisen_I,zero_pow two_ne_zero,zero_div] at he
  linear_combination he - Delta.J_I

end
end ZilberPink.Legendre.CM.Node
