import ZilberPink.MovingPicardOperator
import ZilberPink.MovingPicardCoefficient

/-!
# Analytic dependence of the integrated radial equation

A small Volterra operator has an invertible identity minus
that operator. The resulting endpoint agrees with any
differentiable solution along the interval.
-/

namespace ZilberPink.MovingPicard

open Set Filter Metric
open scoped Topology unitInterval
noncomputable section

variable {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : Fin m → Fin m → ℂ × E → ℂ) (x : Fin m → ℂ) (z : E)

def coefficients : Coeff m := fun i j => pathCoeff (A i j) z

def solution : Body m :=
  (Ring.inverse (1 - operator m (coefficients A z))) (fun i => ContinuousMap.const I (x i))

def endpoint (i : Fin m) : ℂ := solution A x z i 1

variable (ha : ∀ i j (t : I), AnalyticAt ℂ (A i j) (((t:ℝ):ℂ),z))

include ha in
theorem small {R : ℝ} (hR : 0 ≤ R) (hs : (m:ℝ)*R < 1)
    (h : ∀ i j (t : I), ‖A i j (((t:ℝ):ℂ),z)‖ ≤ R) : IsUnit (1 - operator m (coefficients A z)) := by
  apply unit_of_small
  apply lt_of_le_of_lt _ hs
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (pi_norm_le_iff_of_nonneg hR).mpr fun i => (pi_norm_le_iff_of_nonneg hR).mpr fun j => ?_
  apply (ContinuousMap.norm_le _ hR).mpr
  intro t
  rw [coefficients,(pathCoeff_analytic (ha i j)).2 t]
  exact h i j t

include ha in
theorem analytic_endpoint (hu : IsUnit (1 - operator m (coefficients A z))) : AnalyticAt ℂ (endpoint A x) z := by
  have hc : AnalyticAt ℂ (coefficients A) z := analyticAt_pi_iff.mpr fun i =>
    analyticAt_pi_iff.mpr fun j => (pathCoeff_analytic (ha i j)).1
  let u := fun y => 1 - operator m (coefficients A y)
  have hm : AnalyticAt ℂ (operator m) (coefficients A z) := by
    apply ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := Coeff m) (F := Body m →L[ℂ] Body m) (operator m)
  have h : AnalyticAt ℂ u z := analyticAt_const.sub (hm.comp hc)
  have hi : AnalyticAt ℂ Ring.inverse (u z) := by
    exact analyticAt_inverse (𝕜 := ℂ) (A := Body m →L[ℂ] Body m) hu.unit
  let x₀ : Body m := fun i => ContinuousMap.const I (x i)
  let P : (Body m →L[ℂ] Body m) →L[ℂ] Body m := ContinuousLinearMap.apply ℂ (Body m) x₀
  let Q : Scalar →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ (1:I)
  have hp : AnalyticAt ℂ (solution A x) z := by
    change AnalyticAt ℂ (P ∘ Ring.inverse ∘ u) z
    exact (ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := Body m →L[ℂ] Body m) (F := Body m) P _).comp (hi.comp h)
  apply analyticAt_pi_iff.mpr
  intro i
  change AnalyticAt ℂ (Q ∘ fun y => solution A x y i) z
  exact (ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := Scalar) (F := ℂ) Q _).comp (analyticAt_pi_iff.mp hp i)

include ha in
theorem endpoint_eq (hu : IsUnit (1 - operator m (coefficients A z))) {f : ℝ → Fin m → ℂ}
    (h₀ : f 0 = x)
    (hd : ∀ i (t : I), HasDerivAt (fun s => f s i) (∑ j, A i j (((t:ℝ):ℂ),z) * f t j) t) :
    endpoint A x z = f 1 := by
  let y : Body m := fun i => ⟨fun s => f s i,continuous_iff_continuousAt.mpr fun s =>
    (hd i s).continuousAt.comp continuous_subtype_val.continuousAt⟩
  let K := operator m (coefficients A z)
  have he : (1 - K) y = fun i => ContinuousMap.const I (x i) := by
    funext i
    apply ContinuousMap.ext
    intro s
    have hp (t : I) : (∑ j, coefficients A z i j * y j) t = ∑ j, A i j (((t:ℝ):ℂ),z) * f t j := by
      simp only [ContinuousMap.sum_apply,ContinuousMap.mul_apply]
      exact Finset.sum_congr rfl fun j _ => congrArg (· * f t j) ((pathCoeff_analytic (ha i j)).2 t)
    have hf := primitive_eq_sub (f := ∑ j, coefficients A z i j * y j)
      (g := fun t => f t i) (fun t => by rw [hp]; exact hd i t) s
    change f s i - integrate (∑ j, coefficients A z i j * y j) s = x i
    rw [hf,sub_sub_cancel,h₀]
  have hh : solution A x z = y := by
    unfold solution
    rw [← he]
    change (Ring.inverse (1-K) * (1-K)) y = y
    rw [Ring.inverse_mul_cancel _ hu]
    rfl
  funext i
  unfold endpoint
  rw [hh]
  rfl

end
end ZilberPink.MovingPicard
