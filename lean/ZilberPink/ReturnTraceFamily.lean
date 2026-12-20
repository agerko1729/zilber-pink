import ZilberPink.ReturnTraceAnalytic
import ZilberPink.ConjugateReturnOne
import ZilberPink.BoundaryFamilyConstant

/-!
# Entire dependence of ordinary return traces on numerator coefficients

Scalar conjugation acts on the coefficients before taking
analytic continuation around the loop.
-/

namespace ZilberPink.Fuchsian.ConjugateReturn

open Matrix Set Coordinates FilteredLine AffineLine PathCover Infinitesimal
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r n : ℕ} {A B : ℂ → Mat r} {x : punctured P}

theorem return_eq_off (ha : AnalyticOnNhd ℂ A (punctured P)) (hb : AnalyticOnNhd ℂ B (punctured P))
    (he : ∀ z ∉ P, A z = B z) (γ : Path x x) : returnMatrix A γ 1 = returnMatrix B γ 1 := by
  have hd : (1 : Mat r).det ≠ 0 := by simp
  have hf : Horizontal P A B (fun _ => 1) := by
    intro z hz
    rw [he z hz,mul_one,one_mul,sub_self]
    exact hasDerivAt_const z _
  exact (BoundaryFamily.generates_all.return_eq_iff_comparison ha hb hd hd).mpr
    ⟨fun _ => 1,hf,by simp,fun _ _ => hd⟩ γ (mem_univ _)

variable (P : Finset ℂ) (e : Option (Fin r) → ℕ)

theorem analytic_family (y : Coeffs r n → ℂ) {z : ℂ} (hz : z ∉ P) :
    AnalyticAt ℂ (fun w : (Coeffs r n → ℂ) × ℂ => family P e w.1 none w.2) (y,z) := by
  let U := Coeffs r n → ℂ
  let F := fun w : U × ℂ => family P e w.1 none w.2
  have ht : AnalyticAt ℂ (Prod.snd : U × ℂ → ℂ) (y,z) :=
    (ContinuousLinearMap.snd ℂ U ℂ).analyticAt _
  have hu (s : Coeffs r n) : AnalyticAt ℂ (fun w : U × ℂ => w.1 s) (y,z) :=
    ((ContinuousLinearMap.proj s : U →L[ℂ] ℂ).comp (ContinuousLinearMap.fst ℂ U ℂ)).analyticAt _
  have ha (i j) : AnalyticAt ℂ (fun w => F w i j) (y,z) := by
    unfold F family
    exact (Finset.analyticAt_fun_sum _ fun l _ => (hu (none,i,j,l)).mul (ht.pow l.val)).div
      (((analyticAt_poles P z).comp_of_eq ht rfl).pow _) (pow_ne_zero _ ((poles_ne_zero P z).mpr hz))
  have he : F = fun t => ∑ i, ∑ j, F t i j • (Matrix.single i j 1 : Mat r) := by
    funext t
    simp only [Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single _
  change AnalyticAt ℂ F (y,z)
  rw [he]
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    (ha i j).smul analyticAt_const

theorem analytic_trace_family {x : punctured P} (γ : Path x x) (y : Coeffs r n → ℂ) :
    AnalyticAt ℂ (fun w => (returnMatrix (family P e w none) γ 1).trace) y := by
  have ha := analytic_framedReturn γ (fun s => analytic_family P e y (γ s).property)
    (show AnalyticAt ℂ (fun _ => (1 : Mat r)) y from analyticAt_const) (by simp)
  exact ((traceLinearMap (Fin r) ℂ ℂ).toContinuousLinearMap.analyticAt _).comp ha

end
end ZilberPink.Fuchsian.ConjugateReturn
