import ZilberPink.LegendreGraphEquation
import ZilberPink.LegendreLine

/-!
# Recovering an analytic elliptic parameter graph from a simple plane equation
-/

namespace ZilberPink.Legendre.PlaneGraph

open Coordinates Filter MvPolynomial
open scoped Topology
noncomputable section

variable {p : MvPolynomial (Fin 2) ℂ} {y : ℂ → ℂ}

theorem simple_graph_iff {q : ℂ} (hy : AnalyticAt ℂ y 0)
    (he : ∀ᶠ t in 𝓝 0, eval ![q+t,y t] p = 0) (hn : eval ![q,y 0] (pderiv 1 p) ≠ 0) :
    ∀ᶠ w : ℂ × ℂ in 𝓝 (q,y 0), eval ![w.1,w.2] p = 0 ↔ w.2 = y (w.1-q) := by
  let F := fun v : ℂ × ℂ => eval ![v.2,v.1] p
  have ha : AnalyticAt ℂ F (y 0,q) := by
    apply AnalyticAt.aeval_mvPolynomial
    intro i
    fin_cases i
    · exact analyticAt_snd
    · exact analyticAt_fst
  have hh : F (y 0,q) = 0 := by simpa only [F,add_zero] using he.self_of_nhds
  have hd : HasDerivAt (fun v => F (v,q)) (eval ![q,y 0] (pderiv 1 p)) (y 0) := by
    simpa only [F,mul_zero,id_eq,mul_one,zero_add] using
      hasDerivAt_value p (hasDerivAt_const (y 0) q) (hasDerivAt_id (y 0))
  obtain ⟨Y,_,_,hu⟩ := analytic_simple_root ha hh hd hn
  have ht : Tendsto (fun t => (y t,q+t)) (𝓝 0) (𝓝 (y 0,q)) := by
    simpa only [Pi.add_apply,id_eq,add_zero] using
      (hy.continuousAt.prodMk (continuousAt_const.add continuousAt_id)).tendsto
  have hv : ∀ᶠ t in 𝓝 0, y t = Y (q+t) := by
    filter_upwards [he,ht.eventually hu] with t he' hu'
    exact hu'.mp he'
  have hk : Tendsto (fun w : ℂ × ℂ => w.1-q) (𝓝 (q,y 0)) (𝓝 0) := by
    simpa using (continuous_fst.sub continuous_const : Continuous (fun w : ℂ × ℂ => w.1-q)).tendsto (q,y 0)
  filter_upwards [hk.eventually hv,((continuous_snd.prodMk continuous_fst).tendsto (q,y 0)).eventually hu] with w hv' hu'
  rw [hv',add_sub_cancel]
  exact hu'

theorem graph_of_equation {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {x : X} {A B : Parameter M} (hy : AnalyticAt ℂ y 0) (h₀ : y 0 = B.f x)
    (he : ∀ᶠ t in 𝓝 0, eval ![A.f x+t,y t] p = 0) (hn : eval ![A.f x,y 0] (pderiv 1 p) ≠ 0)
    (hu : M.Near x (fun u => eval ![A.f u,B.f u] p = 0)) :
    M.Near x (fun u => B.f u = y (A.f u - A.f x)) := by
  have h := simple_graph_iff hy he hn
  rw [h₀] at h
  have ht := (A.continuous.prodMk B.continuous).tendsto (M.point x)
  have hh : M.Near x (fun u => eval ![A.f u,B.f u] p = 0 ↔ B.f u = y (A.f u-A.f x)) :=
    (M.eventually_point_iff x _).mp (ht.eventually h)
  exact (hh.and hu).mono fun _ hk => hk.1.mp hk.2

end
end ZilberPink.Legendre.PlaneGraph
