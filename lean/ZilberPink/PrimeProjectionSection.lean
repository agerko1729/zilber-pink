import ZilberPink.ImplicitRoot
import ZilberPink.PrimeChartStep

/-!
# Local sections of a coordinate projection

Outside a proper polynomial zero set on the source, every point
lies on a holomorphic section over the locus of the contracted prime.
-/

namespace ZilberPink.PrimeChart

open Coordinates Filter MvPolynomial
open scoped Topology

variable {n : ℕ}

private theorem analytic_eval (g : MvPolynomial (Fin n) ℂ) (x : Vec n) :
    AnalyticAt ℂ (fun y => eval y g) x :=
  AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) g

theorem generic_section_tail (P : Spec (n + 1)) :
    ∃ d ∉ P.asIdeal, ∀ (z : ℂ) (x : Vec n), Fin.cons z x ∈ locus P → eval (Fin.cons z x) d ≠ 0 →
      ∃ g : Vec n → ℂ, AnalyticAt ℂ g x ∧ g x = z ∧
        ∀ᶠ y in 𝓝 x, y ∈ locus (tail P) → Fin.cons (g y) y ∈ locus P := by
  rcases step P with h | ⟨f, hf, hl, hd, h⟩
  · refine ⟨1, P.isPrime.one_notMem, fun z x _ _ => ⟨fun _ => z, analyticAt_const, rfl, ?_⟩⟩
    exact Eventually.of_forall (fun y hy => h z y hy)
  let L := (finSuccEquiv ℂ n).symm (Polynomial.C f.leadingCoeff)
  let D := (finSuccEquiv ℂ n).symm f.derivative
  have hL : L ∉ P.asIdeal := hl
  refine ⟨L * D, P.isPrime.mul_notMem hL hd, ?_⟩
  intro z x hx hne
  rw [map_mul] at hne
  have h₁ : eval x f.leadingCoeff ≠ 0 := by
    simpa only [L, eval_cons, Polynomial.eval₂_C] using left_ne_zero_of_mul hne
  have h₂ : f.derivative.eval₂ (eval x) z ≠ 0 := by
    simpa only [D, eval_cons] using right_ne_zero_of_mul hne
  have hz : f.eval₂ (eval x) z = 0 := by
    rw [← eval_cons]
    exact hx _ hf
  obtain ⟨g, hg, he, hr⟩ := exists_analytic_root_of_coefficients eval f
    (fun j => analytic_eval (f.coeff j) x) hz h₂
  have ht : Tendsto (fun y => (g y, y)) (𝓝 x) (𝓝 (z, x)) := by
    rw [← he]
    exact (hg.prod analyticAt_id).continuousAt
  refine ⟨g, hg, he, ?_⟩
  filter_upwards [ht.eventually hr, (analytic_eval _ x).continuousAt.eventually_ne h₁] with y hy hn hy'
  exact h (g y) y hy' hn (hy.mpr rfl)

end ZilberPink.PrimeChart
