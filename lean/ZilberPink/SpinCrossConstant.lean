import ZilberPink.SpinCrossRay
import ZilberPink.SpinRotateScalar

/-! The discrepancy of a mixed comparison is projectively constant along its algebraic graph. -/

namespace ZilberPink.Fuchsian.SpinSquare.Cross

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open MvPolynomial
variable {F G B C : ℂ → Mat 3} {x : ℂ} {R : RationalChange 3} {δ : ArithmeticDerivation}
    {a : Fin 3 → ℤ} {Q : Square 3 ℚ} {H : Mat 3} {j l : Fin 3} {f : ℂ → ℂ}

theorem comparison_constant (hv : MovingRay a Q H (highColumn j F) x) (hf : AnalyticAt ℂ f x)
    {p : MvPolynomial (Fin 2) ℂ} (hp : ∀ᶠ t in 𝓝 x, eval ![t,f t] p = 0)
    (hn : ∃ᶠ t in 𝓝 x, eval ![t,f t] (pderiv 1 p) ≠ 0)
    (h : ∀ᶠ t in 𝓝 x, Sample δ F B t ∧ Sample δ G C (f t) ∧ Match (highColumn j F) (highColumn l G) R.l t (f t)) :
    ∀ᶠ t in 𝓝 x, ∃ c : ℂ,
      deltaAction (discrepancy δ F B) (discrepancy δ G C) R.l x (f x) -
        deltaAction (discrepancy δ F B) (discrepancy δ G C) R.l t (f t) = c • R.l := by
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and h)
  let U := Metric.ball x r
  have hU : U ∈ 𝓝 x := Metric.ball_mem_nhds x hr
  have hf' : AnalyticOnNhd ℂ f U := fun _ ht => (hu ht).1
  have hF : ∀ t ∈ U, Sample δ F B t ∧ Sample δ G C (f t) := fun _ ht => ⟨(hu ht).2.1,(hu ht).2.2.1⟩
  filter_upwards [hU] with t ht
  let M := deltaAction (discrepancy δ F B) (discrepancy δ G C) R.l x (f x) -
    deltaAction (discrepancy δ F B) (discrepancy δ G C) R.l t (f t)
  have hm (z : ℂ) (hz : z ∈ U) : Match (highColumn j F) (highColumn l G) M z (f z) := by
    apply (match_iff_bridge (hF z hz).2.det).mpr
    intro i hi
    apply comparison_agrees Metric.isOpen_ball (convex_ball _ _).isPreconnected
      (mem_of_mem_nhds hU) ht hf' hF hp hn R _ z hz
    intro u h'
    exact (match_iff_bridge (hF u h').2.det).mp (hu h').2.2.2 i hi
  have he : ∀ᶠ z in 𝓝 x, rayMatch (highColumn j F) (R.v*M) z z := by
    filter_upwards [hU] with z hz
    exact ((hu hz).2.2.2.reverse (high_ne_zero (hF z hz).1.det)).compose (hm z hz)
  obtain ⟨c,hc⟩ := scalar_of_ray hv.polarized hv.shape hv.analytic hv.nonzero hv.highest hv.moving hv.null he
  refine ⟨c,?_⟩
  simpa only [←mul_assoc,R.lv,one_mul,mul_smul_comm,mul_one] using congrArg (fun X => R.l * X) hc

end
end ZilberPink.Fuchsian.SpinSquare.Cross
