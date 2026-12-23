import ZilberPink.DirichletWeightedSampling
import ZilberPink.DirichletWeightedLaplacian
import ZilberPink.DirichletWeightedTransition
import ZilberPink.DirichletWeightedMesh

/-!
# The energy of the averaged trial has the required quadratic comparison
-/

/-!
## The acceleration of the averaged trial cancels the integrated tension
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

/-!
## Derivatives of a scalar trial along real lines
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Filter Set
open scoped Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem line_jet {f : E → ℝ} {z : E} (h : Smooth f z) (v : E) :
    let g := fun s : ℝ => f (z+s • v)
    (∀ᶠ s in 𝓝 0, DifferentiableAt ℝ g s) ∧
      HasDerivAt g (D v f z) 0 ∧ HasDerivAt (deriv g) (D v (D v f) z) 0 := by
  have ht : Tendsto (fun s : ℝ => z+s • v) (𝓝 0) (𝓝 z) := by
    simpa only [zero_smul,add_zero] using (show Continuous (fun s : ℝ => z+s • v) by fun_prop).tendsto 0
  have hd : ∀ᶠ s in 𝓝 0, HasDerivAt (fun u : ℝ => f (z+u • v)) (D v f (z+s • v)) s :=
    (ht.eventually h.near).mono fun _ hs => along z v _ hs.diff
  have he : z+(0:ℝ) • v = z := by simp
  have hh := along z v 0 (he.symm ▸ (h.D v).diff)
  simp only [zero_smul,add_zero] at hh
  exact ⟨hd.mono fun _ hu => hu.differentiableAt,by simpa only [he] using hd.self_of_nhds,
    hh.congr_of_eventuallyEq (hd.mono fun _ hu => hu.deriv)⟩

theorem imag_DD_zero {g : ℂ → ℝ} (h : Smooth g 0) (he : ∀ s : ℂ, s.re = 0 → g s = g 0) :
    D Complex.I (D Complex.I g) 0 = 0 := by
  have hc : (fun s : ℝ => g (0+s • Complex.I)) = fun _ => g 0 := funext fun _ => he _ (by simp)
  have ht := (line_jet h Complex.I).2.2.deriv
  rw [hc,show deriv (fun _ : ℝ => g 0) = (fun _ => 0) from funext fun _ => deriv_const _ _,deriv_const] at ht
  exact ht.symm

theorem real_jet {f : ℂ → ℝ} (h : Smooth f 0) :
    let g := fun s : ℝ => f s
    (∀ᶠ s in 𝓝 0, DifferentiableAt ℝ g s) ∧
      HasDerivAt g (D 1 f 0) 0 ∧ HasDerivAt (deriv g) (D 1 (D 1 f) 0) 0 := by
  have he : (fun s : ℝ => f (0+s • (1:ℂ))) = fun s : ℝ => f s := by funext s; simp
  simpa only [he] using line_jet h 1

theorem step_jet {f : ℂ → ℝ} {z : ℂ} (h : Smooth f z) (c : ℂ) :
    let g := fun s : ℝ => step c f (s,z)
    (∀ᶠ s in 𝓝 0, DifferentiableAt ℝ g s) ∧
      HasDerivAt g 0 0 ∧ HasDerivAt (deriv g) (operator c f z / 2) 0 := by
  have he : (fun s : ℝ => step c f ((0,z)+s • (1,0))) = fun s : ℝ => step c f (s,z) := by funext s; simp
  have hs : Smooth (step c f) (0,z) := smooth_mesh h _ _ _ _ _ _
  simpa only [he,(step_deriv h c).1,(step_deriv h c).2] using line_jet hs (1,0)

theorem cubic_lower {f : ℝ → ℝ} {s C : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C) (h0 : f 0 = 0)
    (h1 : deriv f 0 = 0) (h2 : 0 ≤ deriv (deriv f) 0)
    (hf : ∀ t ∈ Icc 0 s, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t ∧
      DifferentiableAt ℝ (deriv (deriv f)) t ∧ |deriv (deriv (deriv f)) t| ≤ C) :
    -(C*s^3) ≤ f s := by
  have hh (t : ℝ) (ht : t ∈ Icc 0 s) : |deriv (deriv f) t - deriv (deriv f) 0| ≤ C*s := by
    have hu := (convex_Icc (0:ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hv => (hf u hv).2.2.1.hasDerivAt.hasDerivWithinAt) (fun u hv => (hf u hv).2.2.2)
      (left_mem_Icc.mpr hs) ht
    rw [sub_zero,Real.norm_of_nonneg ht.1] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left ht.2 hC)
  have he := (abs_le.mp (cubic_bound hs hC (fun t ht => (hf t ht).1.hasDerivAt)
    (fun t ht => (hf t ht).2.1.hasDerivAt) hh)).1
  rw [h0,h1,mul_zero,sub_zero,sub_zero] at he
  exact he.trans (sub_le_self _ (by positivity))

end
end ZilberPink.Energy.Dirichlet.Weighted

/-! ## Energy comparison for the averaged trial -/

namespace ZilberPink.Energy.Dirichlet.Weighted.Trials

open Function Matrix Hermitian Filter Set MeasureTheory
open scoped Topology ComplexOrder Matrix.Norms.Frobenius
noncomputable section

variable {t z : ℂ} {r : ℕ} {K : Set ℂ} (P : Trials r K t) (h : P.FixedTransitions) (c : ℂ)

private theorem sampled_value {u : ℂ} (hu : u.re = 0) (hz : z ∈ K) :
    (P.sampled h c).value (u,z) = P.value (t,z) := by
  let H := P.H z
  let F := sampledMean c t H
  have hh : MetricGerm H (t,z) := P.metric z hz
  have ht (x : Point) : F (x+(u,0)) = F x := by
    simp only [F,sampledMean,sample,Function.comp_apply,Prod.fst_add,Prod.snd_add,Complex.add_re,hu,add_zero]
  have he : fderiv ℝ F (u,z) = fderiv ℝ F (0,z) := by
    have ha := fderiv_comp_add_right (𝕜 := ℝ) (f := F) (x := (0,z)) (u,0)
    simpa only [Prod.mk_add_mk,zero_add,add_zero,ht] using ha.symm
  have hv : F (u,z) = H (t,z) := by
    simpa only [Prod.mk_add_mk,zero_add,add_zero] using (ht (0,z)).trans (sampled_zero hh c)
  have hs (w : ℂ × ℂ) : speed F (spa w) (u,z) = speed H (spa w) (t,z) := by
    have hd : W (spa w) F (u,z) = W (spa w) F (0,z) :=
      congrArg (fun L : Point →L[ℝ] Mat r => L (spa w).1 + Complex.I • L (spa w).2) he
    rw [speed,speed,Pi.mul_apply,Pi.mul_apply,Pi.inv_apply,Pi.inv_apply,hv,hd,
      W_spa (sampled_metric hh c).smooth,W_congr _ (sampled_spatial hh c),W_spa hh.smooth]
  change density F (fun _ => 0) Z (u,z) = density H P.μ Z (t,z)
  have ha : Centered (fun _ => 0) (u,z) T :=
    ⟨Smooth.const _,rfl,.of_forall fun _ => W_const _ _⟩
  rw [density,density,ha.deformed_eq,(P.beltrami z hz).deformed_eq]
  simp only [area,current,Z,bar_spa,hs]

theorem sampled_energy {u : ℂ} (hu : u.re = 0) : (P.sampled h c).energy u = P.energy t := by
  unfold energy total
  exact congrArg Complex.re (setIntegral_congr_fun P.compact.isClosed.measurableSet fun z hz =>
    P.sampled_value h c hu hz)

def margin (s : ℝ) := step c P.energy (s,t) - (P.sampled h c).energy s

theorem margin_jet : P.margin h c 0 = 0 ∧ deriv (P.margin h c) 0 = 0 ∧
    0 ≤ deriv (deriv (P.margin h c)) 0 := by
  let R := P.sampled h c
  have hR : P.Samples R c := rfl
  have he := sampled_energy_deriv hR rfl
  have hh : D Complex.I (D Complex.I R.energy) 0 = 0 :=
    imag_DD_zero R.energy_smooth fun u hu => (P.sampled_energy h c hu).trans (P.sampled_energy h c rfl).symm
  have hL : D 1 (D 1 R.energy) 0 = -(total K (P.error c) t).re := by
    have hv := he.2
    change D 1 (D 1 R.energy) 0 + D Complex.I (D Complex.I R.energy) 0 = _ at hv
    simpa only [hh,add_zero] using hv
  let f := fun s : ℝ => step c P.energy (s,t)
  let g := fun s : ℝ => R.energy s
  have hf := step_jet P.energy_smooth c
  have hg := real_jet R.energy_smooth
  have hd : deriv (P.margin h c) =ᶠ[𝓝 0] deriv f - deriv g :=
    (hf.1.and hg.1).mono fun _ hx => deriv_sub hx.1 hx.2
  have h1 := (hf.2.1.sub hg.2.1).deriv
  have h2 := ((hf.2.2.sub hg.2.2).congr_of_eventuallyEq hd).deriv
  refine ⟨?_,?_,?_⟩
  · rw [margin,Complex.ofReal_zero,P.sampled_energy h c rfl,step,mesh_zero,sub_self]
  · simpa only [he.1,sub_zero] using h1
  rw [h2,hL]
  have hv : -(2*(total K (P.error c) t).re) ≤ operator c P.energy t := P.drift_bound c
  linarith only [hv]

theorem comparison {f : ℝ → ℝ} (hf : f =ᶠ[𝓝 0] P.margin h c)
    {s C : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hb : ∀ t ∈ Icc 0 s, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t ∧
      DifferentiableAt ℝ (deriv (deriv f)) t ∧ |deriv (deriv (deriv f)) t| ≤ C) :
    -(C*s^3) ≤ f s := by
  have he : deriv f =ᶠ[𝓝 0] deriv (P.margin h c) :=
    (eventually_eventually_nhds.mpr hf).mono fun _ hh => (show f =ᶠ[𝓝 _] P.margin h c from hh).deriv_eq
  obtain ⟨h0,h1,h2⟩ := P.margin_jet h c
  exact cubic_lower hs hC (hf.eq_of_nhds.trans h0) (hf.deriv_eq.trans h1) (he.deriv_eq.symm ▸ h2) hb

end
end ZilberPink.Energy.Dirichlet.Weighted.Trials
