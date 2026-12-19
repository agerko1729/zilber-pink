import ZilberPink.DirichletIntegral
import ZilberPink.DirichletFrames
import ZilberPink.DirichletSign

/-!
# Smooth stationary metric families in local flat frames

The parameter is centered at t. On the compact truncation K
the spatial coordinate is conformal at that parameter. The
Euler–Lagrange equation is imposed there. The boundary
metric does not vary in the parameter.
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Matrix Hermitian Set MeasureTheory
open scoped Topology Matrix.Norms.Frobenius ComplexOrder

noncomputable section

def T := par hol
def Z := spa hol

structure Family (r : ℕ) (K : Set ℂ) (t : ℂ) where
  H : ℂ → Point → Mat r
  μ : Point → ℂ
  compact : IsCompact K
  null : volume (frontier K) = 0
  metric : ∀ z ∈ K, MetricGerm (H z) (t,z)
  beltrami : ∀ z ∈ K, Centered μ (t,z) T
  transition : ∀ z ∈ K, ∀ᶠ y in 𝓝 (t,z), ∃ A B : Mat r, IsUnit A.det ∧ IsUnit B.det ∧
    H y.2 =ᶠ[𝓝 y] change A B (H z)
  harmonic : ∀ z ∈ interior K, cov (H z) (bar Z) (speed (H z) Z) (t,z) = 0
  boundary : ∀ z ∈ frontier K, ∀ᶠ s in 𝓝 t, H z (s,z) = H z (t,z)

namespace Family

variable {r : ℕ} {K : Set ℂ} {t : ℂ} (P : Family r K t) {z : ℂ}

def data (x : Point) := fields (P.H x.2) P.μ T Z x
def value := Fields.value ∘ P.data
def A := Fields.A ∘ P.data
def B := Fields.B ∘ P.data
def C := Fields.C ∘ P.data
def energy (s : ℂ) := (total K P.value s).re

theorem field_eq (hz : z ∈ K) : P.data =ᶠ[𝓝 (t,z)] fields (P.H z) P.μ T Z := by
  filter_upwards [(P.metric z hz).near,P.transition z hz] with y h hy
  obtain ⟨U,V,hu,hv,he⟩ := hy
  exact fields_change h hu hv he P.μ T Z

theorem value_eq (hz : z ∈ K) : P.value =ᶠ[𝓝 (t,z)] density (P.H z) P.μ Z :=
  (P.field_eq hz).mono fun _ h => congrArg Fields.value h

theorem A_eq (hz : z ∈ K) : P.A =ᶠ[𝓝 (t,z)] fluxA (P.H z) T Z :=
  (P.field_eq hz).mono fun _ h => congrArg Fields.A h

theorem B_eq (hz : z ∈ K) : P.B =ᶠ[𝓝 (t,z)] fluxB (P.H z) T Z :=
  (P.field_eq hz).mono fun _ h => congrArg Fields.B h

theorem C_eq (hz : z ∈ K) : P.C =ᶠ[𝓝 (t,z)] fluxC (P.H z) T Z :=
  (P.field_eq hz).mono fun _ h => congrArg Fields.C h

private theorem transfer {a b : Point → ℂ} (he : a =ᶠ[𝓝 (t,z)] b) (hs : Smooth b (t,z)) :
    Smooth a (t,z) :=
  ((eventually_eventually_nhds.mpr he).and hs).mono fun _ h => h.2.congr_of_eventuallyEq h.1

theorem value_smooth : Along K P.value t := fun z hz =>
  transfer (P.value_eq hz) ((P.metric z hz).density (P.beltrami z hz) Z)

theorem A_smooth : Along K P.A t := fun z hz => transfer (P.A_eq hz) ((P.metric z hz).fluxA T Z)
theorem B_smooth : Along K P.B t := fun z hz => transfer (P.B_eq hz) ((P.metric z hz).fluxB T Z)
theorem C_smooth : Along K P.C t := fun z hz => transfer (P.C_eq hz) ((P.metric z hz).fluxC T Z)

theorem energy_smooth : Smooth P.energy t :=
  (P.value_smooth.smooth_total P.compact).mono fun _ h => Complex.reCLM.contDiff.contDiffAt.comp _ h

theorem energy_integral : P.energy t = ∫ z in K, (P.value (t,z)).re :=
  (Complex.reCLM.integral_comp_comm (P.value_smooth.integrable P.compact)).symm

theorem real_near : ∀ᶠ s in 𝓝 t, ∀ z ∈ K, star (P.value (s,z)) = P.value (s,z) := by
  apply P.compact.eventually_forall_of_forall_eventually
  intro z hz
  filter_upwards [P.value_eq hz,(P.metric z hz).near] with y hy hm
  rw [hy]
  exact density_real hm

include P in
theorem interior_ae : ∀ᵐ z ∂volume.restrict K, z ∈ interior K := by
  have hn : ∀ᵐ z : ℂ ∂volume, z ∉ frontier K := by simpa only [ae_iff,not_not,setOf_mem_eq] using P.null
  filter_upwards [ae_restrict_mem P.compact.isClosed.measurableSet,ae_restrict_of_ae hn] with z hz hn
  by_contra ht
  exact hn ⟨subset_closure hz,ht⟩

end Family

end
end ZilberPink.Energy.Dirichlet
