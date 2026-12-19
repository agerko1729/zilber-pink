import ZilberPink.DirichletPullback
import ZilberPink.DirichletFamily
import ZilberPink.ZVFunctional

/-!
# Energy over a moving compact truncation

The coordinate change is orientation preserving and
injective on the compact set. Target local metrics can
be chosen independently in their own flat frames.
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Matrix Hermitian Set MeasureTheory Dilatation
open scoped Topology Matrix.Norms.Frobenius ComplexOrder

noncomputable section

variable {r : ℕ} {t : ℂ} {K : Set ℂ}

theorem density_congr {H J : ℂ → Mat r} {z : ℂ} (he : H =ᶠ[𝓝 z] J) (μ : ℂ → ℂ) :
    density H μ hol z = density J μ hol z := by
  simp only [density_eq_pair,speed,Pi.mul_apply,Pi.inv_apply,he.eq_of_nhds,W_congr _ he]

namespace Family

variable (P : Family r K t)

theorem energy_center :
    P.energy t = ∫ z in K, Hermitian.density (fun y => P.H z (t,y)) z := by
  rw [P.energy_integral]
  refine setIntegral_congr_fun P.compact.isClosed.measurableSet fun z hz => ?_
  change (density (P.H z) P.μ (spa hol) (t,z)).re = _
  have h := P.metric z hz
  rw [density_slice h.smooth]
  have ht : density (fun y => P.H z (t,y)) (fun y => P.μ (t,y)) hol z =
      area (fun y => P.H z (t,y)) hol z := by simp [density,deformed,(P.beltrami z hz).zero]
  rw [ht,area_eq_density h.spa]

def InCoordinates (s : ℂ) (g : ℂ → ℂ) (D : ℂ → ℝ) : Prop :=
  InjOn g K ∧ ∀ z ∈ K, DifferentiableAt ℝ g z ∧ 0 < (fderiv ℝ g z).det ∧
    antiCoeff (fderiv ℝ g z) = P.μ (s,z) * linearCoeff (fderiv ℝ g z) ∧
    ∃ H : ℂ → Mat r, MetricGerm H (g z) ∧ D (g z) = Hermitian.density H (g z) ∧
      (fun y => P.H z (s,y)) =ᶠ[𝓝 z] H ∘ g

theorem chart_smooth : ∀ᶠ s in 𝓝 t, ∀ z ∈ K, Smooth (P.H z) (s,z) := by
  apply P.compact.eventually_forall_of_forall_eventually
  intro z hz
  filter_upwards [(P.metric z hz).smooth.near,P.transition z hz] with x hx he
  obtain ⟨U,V,_,_,hg⟩ := he
  have hs : Smooth (change U V (P.H z)) x := ((Smooth.const U).mul hx).mul (Smooth.const V)
  exact ((eventually_eventually_nhds.mpr hg).and hs).mono fun _ h => h.2.congr_of_eventuallyEq h.1

theorem energy_moving {g : ℂ → ℂ → ℂ} {D : ℂ → ℂ → ℝ}
    (he : ∀ᶠ s in 𝓝 t, P.InCoordinates s (g s) (D s)) :
    P.energy =ᶠ[𝓝 t] fun s => ∫ y in g s '' K, D s y := by
  filter_upwards [he,P.chart_smooth,P.value_smooth.near P.compact] with s hs hh hv
  have hf : ∀ z ∈ K, HasFDerivWithinAt (g s) (fderiv ℝ (g s) z) K z :=
    fun z hz => (hs.2 z hz).1.hasFDerivAt.hasFDerivWithinAt
  have hi : P.energy s = ∫ z in K, (P.value (s,z)).re :=
    (Complex.reCLM.integral_comp_comm (hv.integrable P.compact)).symm
  rw [hi,integral_image_eq_integral_abs_det_fderiv_smul volume P.compact.isClosed.measurableSet hf hs.1]
  refine setIntegral_congr_fun P.compact.isClosed.measurableSet fun z hz => ?_
  obtain ⟨hd,hp,hb,H,hH,hD,hg⟩ := hs.2 z hz
  change (density (P.H z) P.μ (spa hol) (s,z)).re = |(fderiv ℝ (g s) z).det| * D s (g s z)
  rw [density_slice (hh z hz),density_congr hg,abs_of_pos hp,hD]
  exact density_comp hH hd hb

end Family

end
end ZilberPink.Energy.Dirichlet
