import ZilberPink.DirichletWeightedSampling
import ZilberPink.DirichletWeightedLaplacian

/-!
# The acceleration of the averaged trial cancels the integrated tension
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Matrix Hermitian Filter Set MeasureTheory
open scoped Topology ComplexOrder Matrix.Norms.Frobenius
noncomputable section

variable {t z : ℂ} {r : ℕ} {H : Point → Mat r}

theorem sampled_shear (h : MetricGerm H (t,z)) (c : ℂ) :
    shear (sampledMean c t H) (fun _ => 0) T Z (0,z) = 0 := by
  let F := sampledMean c t H
  have he : (fun y => speed F T (0,y)) =ᶠ[𝓝 z] fun _ => 0 :=
    ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually h.near).mono fun _ hy => (sampled_speed hy c).1
  have hw : W (bar Z) (speed F T) (0,z) = 0 := by
    rw [Z,bar_spa,W_spa ((sampled_metric h c).speed _),W_congr _ he,W_const]
  change shear F _ _ _ _ = 0
  rw [shear,W_const,cov_apply,hw,show speed F T (0,z) = 0 from (sampled_speed h c).1]
  simp only [mul_zero,zero_mul,sub_zero,smul_zero,zero_smul,add_zero]

namespace Trials

variable {K : Set ℂ} (P : Trials r K t) (R : Trials r K 0) (c : ℂ)

def Samples : Prop := R.H = fun z => sampledMean c t (P.H z)

variable {P R c} (hR : P.Samples R c) (hμ : R.μ = fun _ => 0)

include hR hμ in
theorem sampled_first (hz : z ∈ K) : R.first (0,z) = 0 := by
  have h := P.metric z hz
  rw [first,Pi.sub_apply,W_congr _ (R.value_eq hz),W_congr _ (R.A_eq hz),
    Weighted.first (R.metric z hz) (R.beltrami z hz)]
  simp only [show R.H z = sampledMean c t (P.H z) from congrFun hR z,hμ,sampled_shear h c,
    (sampled_speed h c).1,trPair_zero,add_zero,sub_zero,sub_self]

include hR hμ in
theorem sampled_second (hz : z ∈ K) : R.second (0,z) = -P.error c (t,z) := by
  have h := P.metric z hz
  simp only [second,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mixed_congr (R.value_eq hz),
    W_congr _ (R.C_eq hz),W_W_congr (R.A_eq hz),W_W_congr (R.B_eq hz)]
  rw [Weighted.second (R.metric z hz) (R.beltrami z hz)]
  have he : (1/2:ℝ) • residual c (P.H z) T (t,z) = (1/2:ℂ) • residual c (P.H z) T (t,z) := by
    rw [← IsScalarTower.algebraMap_smul ℂ (1/2:ℝ)]
    norm_num
  simp only [show R.H z = sampledMean c t (P.H z) from congrFun hR z,hμ,sampled_shear h c,
    sampled_tau h c,sampled_spatial_tau h c,he,trPair_smul,ric,bracket,(sampled_speed h c).1,
    mul_zero,zero_mul,sub_zero,zero_trPair,trPair_zero,error,pairing]
  ring

include hR hμ in
theorem sampled_energy_deriv : D 1 R.energy 0 = 0 ∧ Weak.lap R.energy 0 = -(total K (P.error c) t).re := by
  have hf : total K R.first 0 = 0 := by
    unfold total
    rw [setIntegral_congr_fun R.compact.isClosed.measurableSet (fun z hz => sampled_first hR hμ hz),integral_zero]
  have hg : total K R.second 0 = -total K (P.error c) t := by
    unfold total
    rw [setIntegral_congr_fun R.compact.isClosed.measurableSet (fun z hz => sampled_second hR hμ hz),integral_neg]
  have hv := congrArg Complex.re (R.W_energy.trans hf)
  have hw := congrArg Complex.re (R.mixed_energy.trans hg)
  rw [W_cx R.energy_smooth] at hv
  rw [mixed_cx R.energy_smooth] at hw
  exact ⟨hv,hw⟩

end Trials
end
end ZilberPink.Energy.Dirichlet.Weighted
