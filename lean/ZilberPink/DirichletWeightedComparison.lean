import ZilberPink.DirichletWeightedAcceleration
import ZilberPink.DirichletWeightedTransition
import ZilberPink.DirichletWeightedLine

/-!
# The energy of the averaged trial has the required quadratic comparison
-/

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
