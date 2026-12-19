import ZilberPink.DirichletWeightedMean
import ZilberPink.DirichletTension

/-!
# Real mesh size as a complex auxiliary parameter
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Matrix Hermitian Filter
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Frobenius
noncomputable section

variable {t z : ℂ} {r : ℕ} {H : Point → Mat r}

def sample (t : ℂ) (p : Point) : ℝ × Point := (p.1.re,t,p.2)

def sampledMean (c t : ℂ) (H : Point → Mat r) := average c T H ∘ sample t

private def sampleMap : Point →L[ℝ] ℝ × Point :=
  (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
    ((0 : Point →L[ℝ] ℂ).prod (ContinuousLinearMap.snd ℝ ℂ ℂ))

private theorem d_sample (t : ℂ) (p : Point) : HasFDerivAt (sample t) sampleMap p :=
  ((Complex.reCLM.hasFDerivAt.comp p hasFDerivAt_fst).prodMk
    ((hasFDerivAt_const t p).prodMk hasFDerivAt_snd))

private theorem sample_D {F : ℝ × Point → Mat r} {p : Point} (h : Smooth F (sample t p)) (v : Point) :
    D v (F ∘ sample t) p = D (sampleMap v) F (sample t p) :=
  DFunLike.congr_fun (h.diff.hasFDerivAt.comp p (d_sample t p)).fderiv v

private theorem sample_DD {F : ℝ × Point → Mat r} {p : Point} (h : Smooth F (sample t p)) (v : Point) :
    D v (D v (F ∘ sample t)) p = D (sampleMap v) (D (sampleMap v) F) (sample t p) := by
  have he : D v (F ∘ sample t) =ᶠ[𝓝 p] D (sampleMap v) F ∘ sample t :=
    ((d_sample t p).continuousAt.tendsto.eventually h.near).mono fun _ hy => sample_D hy v
  exact (DFunLike.congr_fun he.fderiv_eq v).trans (sample_D (h.D _) v)

theorem sampled_metric (h : MetricGerm H (t,z)) (c : ℂ) : MetricGerm (sampledMean c t H) (0,z) := by
  have hp := average_metric h c T
  have hs : ContDiff ℝ ∞ (sample t) :=
    (Complex.reCLM.contDiff.comp contDiff_fst).prodMk (contDiff_const.prodMk contDiff_snd)
  refine .of_smooth ?_ ((d_sample t (0,z)).continuousAt.tendsto.eventually hp.positive)
  exact ((d_sample t (0,z)).continuousAt.tendsto.eventually hp.smooth).mono fun _ hy => hy.comp _ hs.contDiffAt

theorem sampled_zero (h : MetricGerm H (t,z)) (c : ℂ) : sampledMean c t H (0,z) = H (t,z) :=
  average_zero h c T

private theorem sample_re : sampleMap T.1 = (1,0) := rfl

private theorem sample_im : sampleMap T.2 = 0 := by
  change ((-Complex.I).re,0,0) = (0,0,0)
  simp only [Complex.neg_re,Complex.I_re,neg_zero]

theorem sampled_velocity (h : MetricGerm H (t,z)) (c : ℂ) :
    velocity (sampledMean c t H) T.1 (0,z) = 0 ∧ velocity (sampledMean c t H) T.2 (0,z) = 0 := by
  have hp : Smooth (average c T H) (sample t (0,z)) := (average_metric h c T).smooth
  have he : D T.1 (sampledMean c t H) (0,z) = 0 := by
    rw [sampledMean,sample_D hp,sample_re]
    exact D_average h c T
  have hf : D T.2 (sampledMean c t H) (0,z) = 0 := by
    rw [sampledMean,sample_D hp,sample_im,D,map_zero]
  simp only [velocity,Pi.mul_apply,he,hf,mul_zero,and_self]

theorem sampled_speed (h : MetricGerm H (t,z)) (c : ℂ) :
    speed (sampledMean c t H) T (0,z) = 0 ∧ speed (sampledMean c t H) (bar T) (0,z) = 0 := by
  obtain ⟨ha,hb⟩ := sampled_velocity h c
  rw [speed_bar_velocity,speed_velocity]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,ha,hb,smul_zero,add_zero,sub_zero,and_self]

theorem sampled_tau (h : MetricGerm H (t,z)) (c : ℂ) :
    tau (sampledMean c t H) T (0,z) = (1/2:ℝ) • residual c H T (t,z) := by
  have hp : Smooth (average c T H) (sample t (0,z)) := (average_metric h c T).smooth
  have hs := sampled_metric h c
  obtain ⟨ha,hb⟩ := sampled_velocity h c
  rw [tau_velocity hs,D_velocity hs,D_velocity hs,ha,hb,sampled_zero h,sampledMean,sample_DD hp,
    sample_DD hp,sample_re,sample_im]
  have he : D 0 (D 0 (average c T H)) (sample t (0,z)) = 0 := map_zero _
  simp only [he,mul_zero,sub_zero,add_zero]
  exact DD_average h c T

theorem sampled_spatial (h : MetricGerm H (t,z)) (c : ℂ) :
    (fun y => sampledMean c t H (0,y)) =ᶠ[𝓝 z] (fun y => H (t,y)) :=
  ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually h.near).mono fun _ hy => sampled_zero hy c

theorem sampled_spatial_tau (h : MetricGerm H (t,z)) (c : ℂ) :
    tau (sampledMean c t H) Z (0,z) = tau H Z (t,z) := by
  rw [tau,tau,tension_slice (sampled_metric h c),tension_slice h]
  have he := sampled_spatial h c
  have hh (v : ℂ × ℂ) : speed (fun y => sampledMean c t H (0,y)) v =ᶠ[𝓝 z] speed (fun y => H (t,y)) v := by
    filter_upwards [eventually_eventually_nhds.mpr he] with y hy
    change (fun w => sampledMean c t H (0,w)) =ᶠ[𝓝 y] (fun w => H (t,w)) at hy
    simp only [speed,Pi.mul_apply,Pi.inv_apply,W_congr _ hy,hy.eq_of_nhds]
  simp only [tension,cov_apply,W_congr _ (hh hol),(hh hol).eq_of_nhds,(hh (bar hol)).eq_of_nhds]

end
end ZilberPink.Energy.Dirichlet.Weighted
