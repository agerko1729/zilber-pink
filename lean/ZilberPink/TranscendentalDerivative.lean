import Mathlib.Analysis.Calculus.MeanValue
import ZilberPink.ArithmeticFrameChart
import ZilberPink.RegularDerivative

/-!
# Detecting transcendence by a derivative on the relation locus

If all the first derivatives of a regular germ vanish at the
center, they vanish locally by persistence of relations. The
germ is constant on a ball, where any algebraic specialization
then computes its value.
-/

namespace ZilberPink.Specialization.Chart

open Coordinates Filter Metric
open scoped Topology

variable {n d : ℕ} {x : Vec n} {C : Chart x d} {f : Vec d → ℂ}

/-- The parametrization includes algebraic tuples arbitrarily
close to its center. -/
theorem frequently_algebraic (C : Chart x d) :
    ∃ᶠ t in 𝓝 0, ∀ i, IsAlgebraic ℚ (C.g t i) := by
  let q := fun y : Vec n => y ∘ C.idx - x ∘ C.idx
  have hq : Continuous q := (continuous_pi fun i => continuous_apply (C.idx i)).sub continuous_const
  have ht : Tendsto q (𝓝 x) (𝓝 0) := by simpa only [q, sub_self] using hq.tendsto x
  intro h
  obtain ⟨y, ⟨hr, hy⟩, ha, hl⟩ := mem_closure_iff_nhds.mp (algebraic_dense x) _
    (C.recover.and (ht.eventually h))
  have he : C.g (q y) = y := hr hl
  exact hy fun i => (congrFun he i).symm ▸ ha i

namespace Regular

theorem algebraic_of_partials_zero (hc : C.Regular) (hf : RegularOverAlgebraics C.g f)
    (hd : ∀ k, fderiv ℂ f 0 (Pi.single k 1) = 0) : IsAlgebraic ℚ (f 0) := by
  have he : ∀ᶠ t in 𝓝 0, ∀ k, fderiv ℂ f t (Pi.single k 1) = 0 :=
    eventually_all.mpr fun k => (hc.partial_of_regular hf k).eventually_zero C.relations (hd k)
  have hz : ∀ᶠ t in 𝓝 0, fderiv ℂ f t = 0 := by
    filter_upwards [he] with t ht
    have h : (fderiv ℂ f t).toLinearMap = 0 := (Pi.basisFun ℂ (Fin d)).ext fun k => by
      simpa [Pi.basisFun_apply] using ht k
    exact ContinuousLinearMap.coe_injective h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((hf.analyticAt C.analytic).eventually_analyticAt.and hz)
  obtain ⟨p, q, hp⟩ := hf
  obtain ⟨t, ha, ht, _, he'⟩ := (C.frequently_algebraic.and_eventually
    ((show ∀ᶠ t : Vec d in 𝓝 0, t ∈ ball 0 r from ball_mem_nhds _ hr).and hp)).exists
  have hft : f 0 = f t := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
    (fun _ hu => (hball hu).1.differentiableAt.differentiableWithinAt)
    (fun _ hu => (hball hu).2) (mem_ball_self hr) ht
  rw [hft, he']
  exact mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).div_mem
    (mem_algebraicClosure_iff.mpr (algebraic_value ha p))
    (mem_algebraicClosure_iff.mpr (algebraic_value ha q)))

theorem exists_derivative_ne_zero (hc : C.Regular) {i : Fin n}
    (hi : ¬ IsAlgebraic ℚ (x i)) :
    ∃ k : Fin d, fderiv ℂ (fun t => C.g t i) 0 (Pi.single k 1) ≠ 0 := by
  by_contra! h
  have hf : RegularOverAlgebraics C.g (fun t => C.g t i) := by
    simpa only [MvPolynomial.eval₂_X] using
      RegularOverAlgebraics.polynomial (z := C.g) (MvPolynomial.X i)
  exact hi (by simpa only [C.center] using hc.algebraic_of_partials_zero hf h)

end Regular
end ZilberPink.Specialization.Chart
