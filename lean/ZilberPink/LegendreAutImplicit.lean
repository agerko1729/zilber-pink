import ZilberPink.LegendreGraphWedge
import ZilberPink.ImplicitRoot

/-!
# Solving the period matching equation at a marked point

The Wronskian prevents the vertical derivative from vanishing.
The point need not be regular on an algebraic plane curve.
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

namespace PlaneGraph

def vertical (A B : Mat 2) : ℂ := A 0 0 * B 1 1 - A 1 0 * B 0 1

theorem vertical_ne {A B : Mat 2} (ha : A.det ≠ 0) (hb : B.det ≠ 0) (he : wedge A B = 0) :
    vertical A B ≠ 0 := by
  intro hz
  unfold wedge at he
  unfold vertical at hz
  have h₀ : A 0 0 * B.det = 0 := by
    rw [Matrix.det_fin_two]
    linear_combination B 0 0 * hz - B 0 1 * he
  have h₁ : A 1 0 * B.det = 0 := by
    rw [Matrix.det_fin_two]
    linear_combination B 1 0 * hz - B 1 1 * he
  apply ha
  rw [Matrix.det_fin_two,(mul_eq_zero.mp h₀).resolve_right hb,(mul_eq_zero.mp h₁).resolve_right hb]
  ring

theorem deriv_first {x : ℂ} (hx : x ∉ twice) (T : Mat 2) (i : Fin 2) :
    HasDerivAt (fun z => (T * frame x z) i 0) ((T * frame x x) i 1) x := by
  change HasDerivAt (fun z => ∑ k, T i k * (Patch.pick x).sol z k)
    (∑ k, T i k * deriv (fun z => (Patch.pick x).sol z k) x) x
  exact HasDerivAt.fun_sum fun k _ => ((Patch.pick x).analytic_sol (mem_pick hx) k).differentiableAt.hasDerivAt.const_mul _

theorem implicit_matching {x y : ℂ} (hx : x ∉ twice) (hy : y ∉ twice) (T U : Mat 2)
    (hT : T.det ≠ 0) (hU : U.det ≠ 0) (hm : wedge (T * frame x x) (U * frame y y) = 0) :
    ∃ Y : ℂ → ℂ, AnalyticAt ℂ Y 0 ∧ Y 0 = y ∧
      ∀ᶠ t in 𝓝 0, wedge (along T (fun z => x+z) t) (along U Y t) = 0 := by
  let A := T * frame x x
  let B := U * frame y y
  let F := fun t : ℂ × ℂ => wedge (T * frame x (x+t.2)) (U * frame y t.1)
  have hc (a : ℂ) (ha : a ∉ twice) (S : Mat 2) (i : Fin 2) :
      AnalyticAt ℂ (fun z => (S * frame a z) i 0) a := by
    change AnalyticAt ℂ (fun z => ∑ k, S i k * (Patch.pick a).sol z k) a
    exact Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul ((Patch.pick a).analytic_sol (mem_pick ha) k)
  have ha (i : Fin 2) : AnalyticAt ℂ (fun t : ℂ × ℂ => (T * frame x (x+t.2)) i 0) (y,0) := by
    have hh : AnalyticAt ℂ (fun t : ℂ × ℂ => x+t.2) (y,0) := analyticAt_const.add analyticAt_snd
    exact (hc x hx T i).comp_of_eq hh (add_zero x)
  have hb (i : Fin 2) : AnalyticAt ℂ (fun t : ℂ × ℂ => (U * frame y t.1) i 0) (y,0) :=
    (hc y hy U i).comp_of_eq (show AnalyticAt ℂ Prod.fst (y,(0:ℂ)) from analyticAt_fst) rfl
  have hF : AnalyticAt ℂ F (y,0) := ((ha 0).mul (hb 1)).sub ((ha 1).mul (hb 0))
  have hf : F (y,0) = 0 := by simpa only [F,add_zero] using hm
  have hd : HasDerivAt (fun z => F (z,0)) (vertical A B) y := by
    simp only [F,add_zero]
    exact ((deriv_first hy U 1).const_mul (A 0 0)).sub ((deriv_first hy U 0).const_mul (A 1 0))
  have hn : vertical A B ≠ 0 := vertical_ne (by rw [Matrix.det_mul]; exact mul_ne_zero hT (det_frame hx))
    (by rw [Matrix.det_mul]; exact mul_ne_zero hU (det_frame hy)) hm
  obtain ⟨Y,hY,h₀,he⟩ := analytic_simple_root hF hf hd hn
  have ht : Tendsto (fun z => (Y z,z)) (𝓝 0) (𝓝 (y,0)) := by
    simpa only [h₀,id_eq] using (hY.continuousAt.prodMk continuousAt_id).tendsto
  refine ⟨Y,hY,h₀,?_⟩
  filter_upwards [ht.eventually he] with t h
  simpa only [along,add_zero,h₀,F] using h.mpr rfl

end PlaneGraph
end
end ZilberPink.Legendre
