import ZilberPink.ImplicitRoot
import ZilberPink.LocalChart
import ZilberPink.PrimeChartLocus

/-!
# A local chart for a prime with one additional relation

The leading coefficient and the derivative must be nonzero at
the center. The prior chart is on the contracted prime locus.
-/

namespace ZilberPink.PrimeChart

open Coordinates Filter MvPolynomial
open scoped Topology

variable {d n : ℕ}

private theorem analytic_eval (g : MvPolynomial (Fin n) ℂ) (x : Vec n) :
    AnalyticAt ℂ (fun y => eval y g) x :=
  AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) g

theorem chart_of_root (P : Spec (n + 1)) (f : Polynomial (MvPolynomial (Fin n) ℂ))
    (hf : (finSuccEquiv ℂ n).symm f ∈ P.asIdeal)
    (he : ∀ (z : ℂ) (x : Vec n), x ∈ locus (tail P) → eval x f.leadingCoeff ≠ 0 →
      f.eval₂ (eval x) z = 0 → Fin.cons z x ∈ locus P)
    {z : ℂ} {x : Vec n} (c : LocalChart (locus (tail P)) x d)
    (hx : Fin.cons z x ∈ locus P) (hl : eval x f.leadingCoeff ≠ 0)
    (hd : f.derivative.eval₂ (eval x) z ≠ 0) :
    Nonempty (LocalChart (locus P) (Fin.cons z x) d) := by
  have hroot (w : ℂ) (y : Vec n) (hy : Fin.cons w y ∈ locus P) :
      f.eval₂ (eval y) w = 0 := by
    rw [← eval_cons]
    exact hy _ hf
  obtain ⟨g, ha, hg, hr⟩ := exists_analytic_root_of_coefficients eval f
    (fun j => analytic_eval (f.coeff j) x) (hroot z x hx) hd
  have hn : ContinuousAt (fun t : ℂ × Vec n => eval t.2 f.leadingCoeff) (z, x) :=
    ((analytic_eval _ x).comp_of_eq analyticAt_snd rfl).continuousAt
  refine ⟨c.withGraph ha hg ?_⟩
  filter_upwards [hr, hn.eventually_ne hl] with t ht hn'
  constructor
  · intro hm
    exact ⟨mem_tail (P := P) (y := Fin.cons t.1 t.2) hm, ht.mp (hroot t.1 t.2 hm)⟩
  · rintro ⟨hm, heq⟩
    exact he t.1 t.2 hm hn' (ht.mpr heq)

end ZilberPink.PrimeChart
