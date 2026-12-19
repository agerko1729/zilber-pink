import ZilberPink.DirichletVariation
import ZilberPink.DirichletWeightedEstimate

/-!
# A family of trials on one truncation

Both tensions are unrestricted. Only transition laws,
regularity, and fixed boundary values are imposed.
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Filter Matrix Hermitian Set MeasureTheory
open scoped Topology Matrix.Norms.Frobenius ComplexOrder
noncomputable section

structure Trials (r : ℕ) (K : Set ℂ) (t : ℂ) where
  H : ℂ → Point → Mat r
  μ : Point → ℂ
  compact : IsCompact K
  null : volume (frontier K) = 0
  metric : ∀ z ∈ K, MetricGerm (H z) (t,z)
  beltrami : ∀ z ∈ K, Centered μ (t,z) T
  transition : ∀ z ∈ K, ∀ᶠ y in 𝓝 (t,z), ∃ A B : Mat r, IsUnit A.det ∧ IsUnit B.det ∧
    H y.2 =ᶠ[𝓝 y] change A B (H z)
  boundary : ∀ z ∈ frontier K, ∀ᶠ s in 𝓝 t, H z (s,z) = H z (t,z)

namespace Trials

variable {r : ℕ} {K : Set ℂ} {t : ℂ} (P : Trials r K t) {z : ℂ}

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

theorem boundary_A (hz : z ∈ frontier K) : ∀ᶠ s in 𝓝 t, P.A (s,z) = 0 := by
  have h := speed_par_zero (P.metric z (P.compact.isClosed.frontier_subset hz)) (P.boundary z hz) hol
  filter_upwards [h] with s hs
  change trPair (speed (P.H z) (par hol) (s,z)) _ = 0
  rw [hs,zero_trPair]

theorem boundary_B (hz : z ∈ frontier K) : ∀ᶠ s in 𝓝 t, P.B (s,z) = 0 := by
  have h := speed_par_zero (P.metric z (P.compact.isClosed.frontier_subset hz)) (P.boundary z hz) hol
  filter_upwards [h] with s hs
  change trPair _ (speed (P.H z) (par hol) (s,z)) = 0
  rw [hs,trPair_zero]

theorem boundary_C (hz : z ∈ frontier K) : P.C (t,z) = 0 := by
  have h := P.metric z (P.compact.isClosed.frontier_subset hz)
  have he := speed_par_zero h (P.boundary z hz) hol
  change trPair _ (cov (P.H z) (bar (par hol)) (speed (P.H z) (par hol)) (t,z)) = 0
  rw [cov_apply,bar_par,W_par_zero (h.speed (par hol)) he,he.self_of_nhds,mul_zero,zero_mul,sub_zero,
    smul_zero,add_zero,trPair_zero]

theorem A_zero : total K (W Z P.A) t = 0 :=
  total_spa_zero P.compact P.null P.A_smooth (fun _ hz => (P.boundary_A hz).self_of_nhds) hol

theorem C_zero : total K (W (bar Z) P.C) t = 0 := by
  rw [Z,bar_spa]
  exact total_spa_zero P.compact P.null P.C_smooth (fun _ hz => P.boundary_C hz) _

theorem WA_zero : total K (W Z (W (bar T) P.A)) t = 0 := by
  rw [T,bar_par]
  exact total_spa_zero P.compact P.null (P.A_smooth.W _) (fun z hz =>
    W_par_zero (P.A_smooth z (P.compact.isClosed.frontier_subset hz)) (P.boundary_A hz) _) hol

theorem WB_zero : total K (W (bar Z) (W (bar T) P.B)) t = 0 := by
  rw [T,bar_par,Z,bar_spa]
  exact total_spa_zero P.compact P.null (P.B_smooth.W _) (fun z hz =>
    W_par_zero (P.B_smooth z (P.compact.isClosed.frontier_subset hz)) (P.boundary_B hz) _) _

def error (c : ℂ) (x : Point) := pairing c (P.H x.2) T Z x

theorem error_smooth (c : ℂ) : Along K (P.error c) t := by
  intro z hz
  have h := P.metric z hz
  have he : P.error c =ᶠ[𝓝 (t,z)] pairing c (P.H z) T Z := by
    filter_upwards [h.near,P.transition z hz] with y hy hu
    obtain ⟨U,V,hU,hV,hUV⟩ := hu
    simp only [error,pairing,residual,trPair_add,trPair_smul,tau,
      cov_change hy hU hV hUV,speed_change hy.smooth hU hUV,trPair_change hV]
  exact transfer he ((h.cov _ (h.speed _)).current
    (((h.cov _ (h.speed _)).add ((h.speed _).scale _)).add ((h.speed _).scale _)))

end Trials
end
end ZilberPink.Energy.Dirichlet.Weighted
