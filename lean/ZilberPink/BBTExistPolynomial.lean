import ZilberPink.ACYTaylor
import ZilberPink.OrbitTestDegree

/-!
# Polynomial jets detect vanishing up to the degree of a polynomial
-/

namespace ZilberPink.Coordinates.Jets

open Asymptotics Filter MvPolynomial
open scoped Topology

theorem polynomial_eq_zero_of_vanishing {d k : ℕ} {p : MvPolynomial (Fin d) ℂ}
    (hd : p.totalDegree ≤ k) (h : (fun x => eval x p) =O[𝓝 0] fun x => ‖x‖^(k+1)) : p = 0 := by
  have hf : AnalyticAt ℂ (fun x : Vec d => eval x p) 0 :=
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) p
  obtain ⟨T,hT⟩ := hf
  have hz (i : ℕ) (v : Vec d) : T i (fun _ => v) = 0 := by
    rcases lt_or_ge i (k+1) with hi|hi
    · exact (vanishing_iff_taylor hT).mp h i hi v
    apply Fuchsian.line_taylor_eq_zero hT (q := OrbitDescent.onLine v p)
    · exact Eventually.of_forall fun a => by simp [Fuchsian.line,OrbitDescent.eval_onLine]
    exact ((OrbitDescent.degree_onLine v p).trans hd).trans_lt hi
  by_contra hn
  apply PrimeChart.frequently_eval_ne hn 0
  filter_upwards [hT.eventually_hasSum_sub] with x hx
  simp only [hz] at hx
  exact not_ne_iff.mpr (hx.unique hasSum_zero)

end ZilberPink.Coordinates.Jets
