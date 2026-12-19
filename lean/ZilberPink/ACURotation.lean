import ZilberPink.ACQDisk
import ZilberPink.ExpProduct
import ZilberPink.EAInverse

/-!
# Translating a logarithmic frame

In a coordinate centered at a logarithmic parameter, divide
out the constant nilpotent flow at that parameter. The
resulting frame extends holomorphically in both the disk
parameter and the new local coordinate.
-/

namespace ZilberPink.Coordinates.Variation.LogDisk

open HodgeMinors Filter Matrix NormedSpace
open scoped Topology

noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M d} {p : ℂ} {r : ℝ} {f : ℂ → X} {x : X} {T : RationalChange d}
    (D : V.LogDisk p r f x T)

open scoped Matrix.Norms.Frobenius in
private theorem tangent_phase (N : Mat d) : tangent (fun s : Vec 1 => phase N (s 0)) 1 = N := by
  let L : Vec 1 →L[ℂ] Mat d := (ContinuousLinearMap.proj 0).smulRight N
  have h := DFunLike.congr_fun (RationalGroup.tangentMap_exp_linear L) 1
  change tangent (fun s : Vec 1 => phase N (s 0)) 1 = (1 : ℂ) • N at h
  simpa only [one_smul] using h

open scoped Matrix.Norms.Elementwise

def rotated (t : ℂ) (s : Vec 1) : Mat d :=
  phase D.N (s 0) * D.A (t * Complex.exp (turn * s 0))

@[simp] theorem rotated_zero (t : ℂ) : D.rotated t 0 = D.A t := by simp [rotated,phase]

theorem frame_add (t z : ℂ) (s : Vec 1) (he : Complex.exp (turn*z) = t) :
    D.frame (Complex.exp (turn*(z+s 0))) (z+s 0) = phase D.N z * D.rotated t s := by
  simp only [frame,mul_add,Complex.exp_add,he,phase_add,mul_assoc,rotated]

theorem rotated_analytic : AnalyticAt ℂ (fun u : ℂ × Vec 1 => D.rotated u.1 u.2) 0 := by
  have ha : AnalyticAt ℂ (fun u : ℂ × Vec 1 => u.2 0) 0 := analyticAt_pi_iff.mp analyticAt_snd 0
  have hg : AnalyticAt ℂ (fun u : ℂ × Vec 1 => u.1 * Complex.exp (turn * u.2 0)) 0 :=
    analyticAt_fst.mul ((analyticAt_const.mul ha).cexp)
  have h₁ := (phase_analytic D.nilp _).comp ha
  have h₂ := D.analytic.comp_of_eq hg (by simp)
  refine analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => ?_
  exact Finset.analyticAt_fun_sum Finset.univ fun k _ => (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp h₁ i) k).mul
    (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp h₂ k) j)

theorem tangent_rotated_zero : tangent (D.rotated 0) 1 = D.N * D.A 0 := by
  let P := fun s : Vec 1 => phase D.N (s 0)
  have hp : AnalyticAt ℂ P 0 := (phase_analytic D.nilp _).comp (analyticAt_pi_iff.mp analyticAt_id 0)
  have hP (i j) := analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hp i) j
  have he : D.rotated 0 = fun s => P s * D.A 0 := funext fun _ => by simp [rotated,P]
  rw [he,tangent_mul_frame (A := P) (B := fun _ => D.A 0) hP (fun _ _ => analyticAt_const)]
  have hz : tangent (fun _ : Vec 1 => D.A 0) 1 = 0 := by ext; simp [tangent]
  rw [hz,mul_zero,zero_add,show tangent P 1 = D.N from tangent_phase D.N]

private theorem analytic_partial {g : ℂ × Vec 1 → ℂ} (hg : AnalyticAt ℂ g 0) :
    AnalyticAt ℂ (fun t => fderiv ℂ (fun s : Vec 1 => g (t,s)) 0 1) 0 := by
  let L : (ℂ × Vec 1 →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (0,1)
  have ha : AnalyticAt ℂ (fun t : ℂ => (t,(0 : Vec 1))) 0 := analyticAt_id.prod analyticAt_const
  have h : AnalyticAt ℂ (fun t => L (fderiv ℂ g (t,0))) 0 :=
    (L.analyticAt _).comp (hg.fderiv.comp_of_eq ha rfl)
  apply h.congr
  filter_upwards [ha.continuousAt.tendsto.eventually hg.eventually_analyticAt] with t ht
  let q := fun s : Vec 1 => (t,s)
  have hq : HasFDerivAt q (ContinuousLinearMap.inr ℂ ℂ (Vec 1)) 0 :=
    (hasFDerivAt_const t _).prodMk (hasFDerivAt_id _)
  change _ = fderiv ℂ (g ∘ q) 0 1
  rw [(ht.differentiableAt.hasFDerivAt.comp 0 hq).fderiv]
  rfl

def logTangent (t : ℂ) := (D.A t)⁻¹ * tangent (D.rotated t) 1

theorem analytic_logTangent : AnalyticAt ℂ D.logTangent 0 := by
  have h := D.rotated_analytic
  have ha := (analytic_inv_frame_at D.det).comp D.analytic
  refine analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => ?_
  exact Finset.analyticAt_fun_sum Finset.univ fun k _ => (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ha i) k).mul
    (analytic_partial (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp h k) j))

end
end ZilberPink.Coordinates.Variation.LogDisk
