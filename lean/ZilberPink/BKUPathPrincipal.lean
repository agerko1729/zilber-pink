import ZilberPink.BKUPathMotion
import ZilberPink.BKUPathSecant

/-!
# Logarithmic metric growth in a principal affine open

At each point choose a path to one fixed reference fiber. Secant
lines and disk bounds give a polynomial bound for the marked Weil
diagonals in terms of logarithms of the affine coordinates and the
reciprocal of the defining polynomial. Its coefficients can be complex.
-/

namespace ZilberPink.Coordinates.AffinePrincipal

open Set Filter PunctureChain PrimeChart MvPolynomial
open scoped Topology
noncomputable section

variable {d r : ℕ} {p : Pol d} {hp : p ≠ 0}

private def pathSecant (x y : part p) (t : ℂ) : part p :=
  let v := secant (back p x).val (back p y).val t
  if h : eval v p ≠ 0 then into p ⟨v,h⟩ else x

private theorem holomorphic_pathSecant (x y : part p) {t : ℂ} (h : eval (secant (back p x).val (back p y).val t) p ≠ 0) :
    (model p).HolomorphicCurveAt (pathSecant x y) t := by
  let v := secant (back p x).val (back p y).val
  have ha : AnalyticAt ℂ v t := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hc : ContinuousAt (fun s => eval (v s) p) t := p.continuous_eval.continuousAt.comp ha.continuousAt
  have hh : AnalyticAt ℂ (fun t => (Fin.cons 1 (v t) : Vec (d+1))) t := by
    refine analyticAt_pi_iff.mpr fun i => ?_
    refine Fin.cases analyticAt_const (fun j => analyticAt_pi_iff.mp ha j) i
  refine ⟨0,.of_forall (fun _ => nonzero p _),hh.congr ?_⟩
  filter_upwards [hc.eventually_ne h] with s hs
  change Fin.cons 1 (v s) = (model p).chart 0 (if h : eval (v s) p ≠ 0 then into p ⟨v s,h⟩ else x)
  rw [dif_pos hs,chart_into]

private theorem pathSecant_zero (x y : part p) : pathSecant x y 0 = x := by
  have h : eval (back p x).val p ≠ 0 := (back p x).property
  simp only [pathSecant,secant_zero,dif_pos h]
  exact into_back p x

private theorem pathSecant_one (x y : part p) : pathSecant x y 1 = y := by
  have h : eval (back p y).val p ≠ 0 := (back p y).property
  simp only [pathSecant,secant_one,dif_pos h]
  exact into_back p y

theorem metricPath_budget (V : Variation (obj p hp).M r) (z : (obj p hp).X) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ (x : (obj p hp).X) (R : ℝ), 0 ≤ R →
      Budget p (back p x).val R → V.MetricPath z x (C*(1+R)^N) := by
  obtain ⟨C,N,hC,h⟩ := V.metricPath_punctures (obj p hp).smooth p.totalDegree
  obtain ⟨R₀,hR₀,hr⟩ := secant_punctures p
  obtain ⟨S,hS,hz⟩ := exists_budget (back p z).property
  let γ := Path.refl ((obj p hp).M.point z)
  obtain ⟨K,hK⟩ := (finite_range (fun i =>
    (weilForm V.weight V.label (V.Q z) (V.transportedFrame γ).val i i).re)).bddAbove
  let U := max 1 K
  have hU : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hu : V.MetricPath z z U := ⟨γ,fun i => (hK ⟨i,rfl⟩).trans (le_max_right _ _)⟩
  let A := (p.totalDegree:ℝ)+3
  have hA : 0 < A := by unfold A; positivity
  refine ⟨C*(1+A*(1+R₀+S))^N*U,N,by positivity,fun x R hR hx => ?_⟩
  let T := R₀+S+R
  have ht : 0 ≤ T := by unfold T; linarith
  obtain ⟨P,hn,he,hd⟩ := hr T (by unfold T; linarith) _ _ (hz.mono (by unfold T; linarith))
    (hx.mono (by unfold T; linarith))
  have hf := h P (A*T) hn (mul_nonneg hA.le ht) hd (pathSecant z x)
    (fun t ht => holomorphic_pathSecant z x (mt (he t).mpr ht)) z U hU.le
  rw [pathSecant_zero,pathSecant_one] at hf
  apply (hf hu).mono
  calc
    _ ≤ C * ((1+A*(1+R₀+S))*(1+R))^N * U := by
      gcongr
      unfold T
      nlinarith only [hR,hA,mul_nonneg (mul_nonneg hA.le (add_nonneg hR₀ hS)) hR]
    _ = _ := by rw [mul_pow];ring

/-- Both logarithms are nonnegative, including close to the finite boundary. -/
def logBudget (p : Pol d) (x : Vec d) : ℝ := Real.log (1+‖x‖) + Real.log (1+‖eval x p‖⁻¹)

theorem metricPath_log (V : Variation (obj p hp).M r) (z : (obj p hp).X) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ x : (obj p hp).X,
      V.MetricPath z x (C*(1+logBudget p (back p x).val)^N) := by
  obtain ⟨C,N,hC,h⟩ := metricPath_budget V z
  refine ⟨C,N,hC,fun x => ?_⟩
  let a := (back p x).val
  have ha : 0 < ‖eval a p‖ := norm_pos_iff.mpr (back p x).property
  have ha' := inv_pos.mpr ha
  have hb : 0 ≤ Real.log (1+‖a‖) := Real.log_nonneg (by linarith [norm_nonneg a])
  have hc : 0 ≤ Real.log (1+‖eval a p‖⁻¹) := Real.log_nonneg (by linarith)
  apply h x (logBudget p a) (add_nonneg hb hc)
  constructor
  · exact (show ‖a‖ ≤ 1+‖a‖ by linarith).trans
      ((Real.log_le_iff_le_exp (by positivity)).mp (le_add_of_nonneg_right hc))
  · rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) ha]
    exact (show ‖eval a p‖⁻¹ ≤ 1+‖eval a p‖⁻¹ by linarith).trans
      ((Real.log_le_iff_le_exp (by positivity)).mp (le_add_of_nonneg_left hb))

end
end ZilberPink.Coordinates.AffinePrincipal
