import ZilberPink.SpinGraphOrient
import ZilberPink.SpinGraphFixed
import ZilberPink.ModularDescentScalar

/-!
# A nonstationary Legendre coordinate for a split ternary variation
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

open AffineLine Filter PlaneVariation Legendre
open scoped Topology

variable {P : Finset ℂ} {V : Variation (model P) 3} {A : ℂ → Mat 3}
    {C : Realization V A} {i : Space P} {j : Fin 3} {e : RationalChange 3}

theorem exists_parameter (h : FlatForm.Adapted C (fun _ => 1)) (hw : V.weight = 0)
    (hs : Shape V.label) (hj : V.label j = 1) (he : SplitForm (e.pushPairing (V.Q i))) :
    ∃ (f : ℂ → ℂ) (b : Space twice) (g : RationalChange 3),
      AnalyticAt ℂ f (coord i) ∧ f (coord i) = coord b ∧ SplitForm (g.pushPairing (V.Q i)) ∧
        ∀ᶠ t in 𝓝 (coord i), f t ∉ twice ∧
          raySlope C i j g t = usual.charts.value b (line twice (f t)) := by
  have hv := (conic_ray C i j e h hw hs hj he).self_of_nhds.2.1
  obtain ⟨u,hu,ht⟩ := exists_upper C i j he hv
  have hh := conic_ray C i j u h hw hs hj hu
  have ha : AnalyticAt ℂ (raySlope C i j u) (coord i) :=
    (analytic_ray C i j u 1).div (analytic_ray C i j u 2) hh.self_of_nhds.2.1.2.1
  obtain ⟨T,l,f,hf,hl,hr,hv'⟩ := ModularDescent.local_parameter ha ht
  have hz : f (coord i) ∉ twice := by simpa [twice] using ModularDescent.avoids hl
  let b := AffineLine.of (f (coord i)) hz
  refine ⟨f,b,squareChange (CM.modularChange T)*u,hf,rfl,hu.squareChange _,?_⟩
  filter_upwards [hh,hv',hf.continuousAt.eventually (twice.finite_toSet.isClosed.isOpen_compl.mem_nhds hz),
    (Complex.continuous_im.continuousAt.comp ha.continuousAt).eventually_const_lt ht] with t h₁ h₂ h₃ h₄
  refine ⟨h₃,?_⟩
  rw [ray_modular C i j T h₁.2.1 h₄,h₂.1,hr]
  change _ = (Patch.pick (coord b - 0)).value (coord (line twice (f t)) - 0)
  rw [coord_line h₃,sub_zero,sub_zero];rfl

theorem frequently_moving (h : FlatForm.Adapted C (fun _ => 1)) (hw : V.weight = 0)
    (hs : Shape V.label) (hj : V.label j = 1) (he : SplitForm (e.pushPairing (V.Q i)))
    (hp : 0 < V.data.p (whole (Space P))) (ht : 0 < (raySlope C i j e (coord i)).im) :
    ∃ᶠ t in 𝓝 (coord i), deriv (raySlope C i j e) t ≠ 0 := by
  let u := raySlope C i j e
  have hh := conic_ray C i j e h hw hs hj he
  have ha : AnalyticAt ℂ u (coord i) :=
    (analytic_ray C i j e 1).div (analytic_ray C i j e 2) hh.self_of_nhds.2.1.2.1
  intro hn
  obtain ⟨r,hr,hv⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and hn)
  have hc : ∀ᶠ t in 𝓝 (coord i), u t = u (coord i) := by
    filter_upwards [Metric.ball_mem_nhds _ hr] with t h₁
    exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun v h₂ => (hv h₂).1.differentiableAt.differentiableWithinAt)
      (fun v h₂ => not_ne_iff.mp (hv h₂).2) h₁ (Metric.mem_ball_self hr)
  apply not_fixed hw hs hp he ht
  refine (near_coord (hh.and hc)).mono fun v h₁ => ?_
  have hd : raySlope C i j e (coord v) = raySlope C i j e (coord i) := h₁.2
  simpa only [hd,line_coord] using h₁.1.2.2

end
end ZilberPink.Fuchsian.SpinSquare
