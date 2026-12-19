import ZilberPink.BBTSquareGroup
import ZilberPink.BBTLegendreDomain
import ZilberPink.TransvectionBlock

/-!
# Two upper half-plane slopes in the flag variety of rank four
-/

namespace ZilberPink.Legendre.ModularSquare

open Coordinates HodgeSum Set Function Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

def upper : Set (Vec 2) := {v | ∀ i, 0 < (v i).im}

theorem open_upper : IsOpen upper := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact eventually_all.mpr fun i =>
    continuousAt_const.eventually_lt (Complex.continuous_im.comp (continuous_apply i)).continuousAt (hx i)

theorem convex_upper : Convex ℝ upper := by
  intro x hx y hy a b ha hb hab i
  change 0 < (a • x i + b • y i).im
  simp only [Complex.add_im,Complex.smul_im,smul_eq_mul]
  rcases ha.eq_or_lt with ht | ht
  · rw [← ht] at hab ⊢
    simpa [show b = 1 by linarith only [hab]] using hy i
  exact add_pos_of_pos_of_nonneg (mul_pos ht (hx i)) (mul_nonneg hb (hy i).le)

def frame (v : Vec 2) : Mat 4 := block (UpperCharts.frame (v 0) 0) (UpperCharts.frame (v 1) 0)

theorem analytic_frame (v : Vec 2) : AnalyticAt ℂ frame v := by
  have ha (i : Fin 2) : AnalyticAt ℂ (fun u : Vec 2 => UpperCharts.frame (u i) 0) v :=
    (UpperCharts.analytic_flag _).comp_of_eq (analyticAt_pi_iff.mp analyticAt_id i) rfl
  exact ((Transvection.blocks 2 2).toContinuousLinearMap.analyticAt _).comp ((ha 0).prod (ha 1))

theorem step_block_eq {A B C D : Mat 2} {p : ℤ}
    (ha : step UpperCharts.label A p = step UpperCharts.label C p)
    (hb : step UpperCharts.label B p = step UpperCharts.label D p) :
    step label (block A B) p = step label (block C D) p := by
  ext v
  unfold label
  rw [mem_step,mem_step,ha,hb]

theorem flag_block {A B : Mat 2} (ha : A ∈ UpperCharts.Flags) (hb : B ∈ UpperCharts.Flags) :
    block A B ∈ Flags := by
  obtain ⟨ha,C,hC,hac⟩ := ha
  obtain ⟨hb,D,hD,hbd⟩ := hb
  exact ⟨by rw [block_det]; exact mul_ne_zero ha hb,block C D,hC.block hD,fun p => step_block_eq (hac p) (hbd p)⟩

theorem frame_flag {v : Vec 2} (hv : v ∈ upper) : frame v ∈ Flags :=
  flag_block (UpperCharts.frame_flag (hv 0)) (UpperCharts.frame_flag (hv 1))

def Displays (B : Mat 4) (v : Vec 2) : Prop :=
  v ∈ upper ∧ ∀ p, step label B p = step label (frame v) p

theorem displays_block {A B : Mat 2} (ha : A ∈ UpperCharts.Flags) (hb : B ∈ UpperCharts.Flags) :
    Displays (block A B) ![UpperCharts.slope A,UpperCharts.slope B] := by
  have h : ![UpperCharts.slope A,UpperCharts.slope B] ∈ upper := by
    intro i
    fin_cases i
    · exact (UpperCharts.upper_column ha).2
    · exact (UpperCharts.upper_column hb).2
  refine ⟨h,fun p => step_block_eq ?_ ?_⟩
  · exact (UpperCharts.steps_iff_slope ha (UpperCharts.frame_flag (h 0))).mpr
      (UpperCharts.slope_frame _ _).symm p
  exact (UpperCharts.steps_iff_slope hb (UpperCharts.frame_flag (h 1))).mpr
    (UpperCharts.slope_frame _ _).symm p

theorem displays_of_steps {A B : Mat 4} {v : Vec 2}
    (he : ∀ p, step label A p = step label B p) (h : Displays B v) : Displays A v :=
  ⟨h.1,fun p => (he p).trans (h.2 p)⟩

end
end ZilberPink.Legendre.ModularSquare
