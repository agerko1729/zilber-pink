import ZilberPink.ZLJacobian
import ZilberPink.ImplicitRoot

/-!
# A nonsingular plane equation and the velocity of its graph
-/

namespace ZilberPink.Legendre.PlaneGraph

open MvPolynomial Filter Coordinates
open scoped Topology
noncomputable section

variable (p : MvPolynomial (Fin 2) ℂ)

theorem hasDerivAt_value {f g : ℂ → ℂ} {a b t : ℂ} (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    HasDerivAt (fun z => eval ![f z,g z] p)
      (eval ![f t,g t] (pderiv 0 p) * a + eval ![f t,g t] (pderiv 1 p) * b) t := by
  have H : HasDerivAt (fun z => ![f z,g z]) ![a,b] t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hf
    · exact hg
  have hp : AnalyticAt ℂ (fun z => eval z p) ![f t,g t] :=
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) p
  apply (hp.differentiableAt.hasFDerivAt.comp_hasDerivAt t H).congr_deriv
  rw [Precision.Locus.differential,dotProduct,Fin.sum_univ_two]
  rfl

theorem exists_graph {x y : ℂ} (hz : eval ![x,y] p = 0) (hn : eval ![x,y] (pderiv 1 p) ≠ 0) :
    ∃ Y : ℂ → ℂ, AnalyticAt ℂ Y 0 ∧ Y 0 = y ∧ ∀ᶠ t in 𝓝 0, eval ![x+t,Y t] p = 0 := by
  let F := fun z : ℂ × ℂ => eval ![x+z.2,z.1] p
  have ha : AnalyticAt ℂ F (y,0) := by
    apply AnalyticAt.aeval_mvPolynomial
    intro i
    fin_cases i
    · exact analyticAt_const.add analyticAt_snd
    · exact analyticAt_fst
  have hh : F (y,0) = 0 := by simpa [F] using hz
  have hd : HasDerivAt (fun w => F (w,0)) (eval ![x,y] (pderiv 1 p)) y := by
    simpa only [F,add_zero,mul_zero,id_eq,mul_one,zero_add] using
      hasDerivAt_value p (hasDerivAt_const y x) (hasDerivAt_id y)
  obtain ⟨Y,hY,h₀,he⟩ := analytic_simple_root ha hh hd hn
  have ht : Tendsto (fun z => (Y z,z)) (𝓝 0) (𝓝 (y,0)) := by
    simpa only [h₀,id_eq] using (hY.continuousAt.prodMk continuousAt_id).tendsto
  exact ⟨Y,hY,h₀,(ht.eventually he).mono fun _ h => h.mpr rfl⟩

def point (x : ℂ) (y : ℂ → ℂ) (t : ℂ) : Vec 2 := ![x+t,y t]

theorem analytic_point {x : ℂ} {y : ℂ → ℂ} (hy : AnalyticAt ℂ y 0) : AnalyticAt ℂ (point x y) 0 := by
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact analyticAt_const.add analyticAt_id
  · exact hy

theorem velocity {x : ℂ} {y : ℂ → ℂ} (hy : AnalyticAt ℂ y 0)
    (he : ∀ᶠ t in 𝓝 0, eval ![x+t,y t] p = 0) (hn : eval ![x,y 0] (pderiv 1 p) ≠ 0) :
    deriv y =ᶠ[𝓝 0] fun t => eval (point x y t) (-(pderiv 0 p)) / eval (point x y t) (pderiv 1 p) := by
  have hp : AnalyticAt ℂ (fun t => eval (point x y t) (pderiv 1 p)) 0 :=
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (analytic_point hy)) _
  have hn' : eval (point x y 0) (pderiv 1 p) ≠ 0 := by simpa [point] using hn
  filter_upwards [hy.eventually_analyticAt,he.eventually_nhds,hp.continuousAt.eventually_ne hn'] with t ht he' hnt
  have hl : HasDerivAt (fun z : ℂ => x+z) 1 t := (hasDerivAt_id t).const_add x
  have hd := hasDerivAt_value p hl ht.differentiableAt.hasDerivAt
  have hv := hd.unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq he')
  rw [map_neg,eq_div_iff hnt]
  change deriv y t * eval ![x+t,y t] (pderiv 1 p) = -eval ![x+t,y t] (pderiv 0 p)
  linear_combination hv

end
end ZilberPink.Legendre.PlaneGraph
