import ZilberPink.RestrictedJetDimension
import ZilberPink.RestrictedJetKernel
import ZilberPink.LocalLieExp

/-!
# Equations in exponential coordinates for two groups

The first action carries the moving frame and the second
returns it to the central flag. A transverse linear test
eliminates redundant directions of the second action.
-/

namespace ZilberPink.Coordinates.Jets

open Filter Module NormedSpace
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {d r : ℕ} (U V : Submodule ℂ (Mat r))
    (A B : Mat r →L[ℂ] Mat r) (F : Vec d → Mat r)

def returnTest (u : Vec d × U × V) : Mat r × Mat r :=
  (A (exp u.2.2.val * exp u.2.1.val * F u.1), B (exp u.2.2.val))

theorem analytic_first_action :
    AnalyticAt ℂ (fun u : Vec d × U × V => exp u.2.1.val) 0 :=
  (exp_analytic _).comp ((U.subtypeL.analyticAt _).comp (analyticAt_fst.comp analyticAt_snd))

theorem analytic_returnTest (hf : AnalyticAt ℂ F 0) : AnalyticAt ℂ (returnTest U V A B F) 0 := by
  have h : AnalyticAt ℂ (fun u : Vec d × U × V => exp u.2.2.val) 0 :=
    (exp_analytic _).comp ((V.subtypeL.analyticAt _).comp (analyticAt_snd.comp analyticAt_snd))
  have hk : AnalyticAt ℂ (fun u : Vec d × U × V => F u.1) 0 := hf.comp_of_eq analyticAt_fst rfl
  exact ((A.analyticAt _).comp ((h.fun_mul (analytic_first_action U V)).fun_mul hk)).prod ((B.analyticAt _).comp h)

private theorem deriv_returnTest (hf : AnalyticAt ℂ F 0) (h₀ : F 0 = 1) (x : U) (y : V) :
    fderiv ℂ (returnTest U V A B F) 0 (0,x,y) = (A (y.val+x.val),B y.val) := by
  let v : Vec d × U × V := (0,x,y)
  have hd : HasDerivAt (fun z : ℂ => z • v) v 0 := by simpa using (hasDerivAt_id (0:ℂ)).smul_const v
  have ha := (analytic_returnTest U V A B F hf).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (zero_smul ℂ v).symm
  have he (T : Mat r) : HasDerivAt (fun z : ℂ => exp (z • T)) T 0 := by
    simpa only [zero_smul,exp_zero,one_mul] using hasDerivAt_exp_smul_const T (0 : ℂ)
  have hm : HasDerivAt (fun z : ℂ => exp (z • y.val) * exp (z • x.val)) (y.val+x.val) 0 := by
    simpa only [zero_smul,exp_zero,mul_one,one_mul] using (he y.val).fun_mul (he x.val)
  have hh := (A.hasFDerivAt.comp_hasDerivAt 0 hm).prodMk (B.hasFDerivAt.comp_hasDerivAt 0 (he y.val))
  apply ha.unique
  refine hh.congr_of_eventuallyEq (.of_forall fun z => ?_)
  change (A (exp (z • y.val) * exp (z • x.val) * F (z • 0)),B (exp (z • y.val))) = _
  rw [smul_zero,h₀,mul_one]
  rfl

theorem returnTest_dimension (hf : AnalyticAt ℂ F 0) (h₀ : F 0 = 1)
    (P Q : Submodule ℂ (Mat r)) (hp : ∀ v, A v = 0 → v ∈ P) (hq : ∀ v ∈ Q, B v = 0 → v = 0) :
    (finrank ℂ (fderiv ℂ (returnTest U V A B F) 0).toLinearMap.ker : ℤ) + Filtered.rank P U ≤
      d + finrank ℂ U + Filtered.rank Q V := by
  apply constrained_dimension U V P Q
  intro x y h hy
  change fderiv ℂ (returnTest U V A B F) 0 (0,x,y) = (0,0) at h
  rw [deriv_returnTest U V A B F hf h₀] at h
  obtain ⟨hx,he⟩ := Prod.mk.inj h
  have hz := hq y.val hy he
  exact ⟨Subtype.ext hz,hp _ (by simpa only [hz,zero_add] using hx)⟩

end
end ZilberPink.Coordinates.Jets
