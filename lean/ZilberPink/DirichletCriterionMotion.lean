import ZilberPink.DirichletCriterionMinimum
import ZilberPink.DirichletMoving

/-!
# Smooth minimizing families in flat coordinates

The local representatives are required to represent the
minimizing trials over the open interior. Boundary points
are discarded only in the integrals.
-/

namespace ZilberPink.Energy.Dirichlet

open Matrix Set Filter Hermitian MeasureTheory Dilatation
open scoped Topology Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : ℂ → FlatCover F Ω} {ρ : F →* Mat r}
    (K : ∀ s, FlatMetric (X s) ρ) (D : ℂ → Set ℂ) (t : ℂ)

structure MinimizingMotion where
  g : ℂ → ℂ ≃ₜ ℂ
  H : ℂ → Point → Mat r
  centered : ∀ z ∈ D t, MotionGerm (fun p => g p.1 p.2) t z
  metric : ∀ z ∈ D t, MetricGerm (H z) (t,z)
  transition : ∀ z ∈ D t, ∀ᶠ y in 𝓝 (t,z), ∃ A B : Mat r, IsUnit A.det ∧ IsUnit B.det ∧
    H y.2 =ᶠ[𝓝 y] change A B (H z)
  boundary : ∀ z ∈ frontier (D t), ∀ᶠ s in 𝓝 t, H z (s,z) = H z (t,z)
  minimizes : ∀ᶠ s in 𝓝 t, g s '' D t = D s ∧ ∃ M : Trial (X s) ρ (D s),
    M.Boundary (K s) ∧ M.energy = boundaryEnergy (K s) (D s) ∧
    ∀ z ∈ interior (D t), ∃ S : Sheet (X s), g s z ∈ S.region ∧ MetricGerm (M.value ∘ S.lift) (g s z) ∧
      (fun w => H z (s,w)) =ᶠ[𝓝 z] (M.value ∘ S.lift) ∘ g s

namespace MinimizingMotion

variable {K D t} (L : MinimizingMotion K D t) (hd : RightDeck (X t)) (hc : IsCompact (D t))
    (hs : D t ⊆ (X t).base) (hn : volume (frontier (D t)) = 0)

include hd hc hs hn in
theorem minimum {z : ℂ} (hz : z ∈ interior (D t)) :
    LocalMinimum (fun w => L.H z (t,w)) z := by
  obtain ⟨_,M,hM,he,h⟩ := L.minimizes.self_of_nhds
  obtain ⟨S,hS,_,hG⟩ := h z hz
  have hi := (L.centered z (interior_subset hz)).initial
  have hid : L.g t z = z := hi.eq_of_nhds
  rw [hid] at hS
  refine Trial.localMinimum hd hc hs hn hM he hz hS (L.metric z (interior_subset hz)).spa ?_
  filter_upwards [hG,hi] with w hw hiw
  exact hw.trans (congrArg (M.value ∘ S.lift) hiw)

def family (hd : RightDeck (X t)) (hc : IsCompact (D t))
    (hs : D t ⊆ (X t).base) (hn : volume (frontier (D t)) = 0) : Family r (D t) t where
  H := L.H
  μ := coefficient (fun p => L.g p.1 p.2)
  compact := hc
  null := hn
  metric := L.metric
  beltrami := fun z hz => (L.centered z hz).centered
  transition := L.transition
  harmonic := fun z hz => harmonic_of_localMinimum (L.metric z (interior_subset hz)) (L.minimum hd hc hs hn hz)
  boundary := L.boundary

include L hd hc hs hn in
theorem stationaryAt : StationaryAt (fun s => boundaryEnergy (K s) (D s)) t := by
  let P := L.family hd hc hs hn
  have he : ∀ᶠ s in 𝓝 t, ∀ z ∈ D t,
      let A := fderiv ℝ (L.g s) z
      DifferentiableAt ℝ (L.g s) z ∧ 0 < A.det ∧ antiCoeff A = P.μ (s,z) * linearCoeff A := by
    apply hc.eventually_forall_of_forall_eventually
    exact fun z hz => (L.centered z hz).geometry
  refine ⟨r,D t,P,?_⟩
  filter_upwards [L.minimizes,he,P.chart_smooth,P.value_smooth.near hc] with s hL hder hh hv
  obtain ⟨hg,M,_,hM,h⟩ := hL
  have hi : P.energy s = ∫ z in D t, (P.value (s,z)).re :=
    (Complex.reCLM.integral_comp_comm (hv.integrable hc)).symm
  have hf : ∀ z ∈ D t, HasFDerivWithinAt (L.g s) (fderiv ℝ (L.g s) z) (D t) z :=
    fun z hz => (hder z hz).1.hasFDerivAt.hasFDerivWithinAt
  have hm : M.energy = ∫ y in L.g s '' D t, M.baseDensity y := by rw [hg]; rfl
  rw [← hM,hm,hi,integral_image_eq_integral_abs_det_fderiv_smul volume hc.isClosed.measurableSet hf
    (L.g s).injective.injOn]
  symm
  refine integral_congr_ae ?_
  filter_upwards [P.interior_ae] with z hz
  have hzi := interior_subset hz
  obtain ⟨hdi,hp,hb⟩ := hder z hzi
  obtain ⟨S,hS,hF,hG⟩ := h z hz
  have hgi : L.g s z ∈ interior (D s) := by
    rw [← hg,← (L.g s).image_interior]
    exact mem_image_of_mem _ hz
  have hcs : IsCompact (D s) := hg ▸ hc.image (L.g s).continuous
  have hde := M.density_sheet S (K s) hcs hgi hS
  change (density (P.H z) P.μ (spa hol) (s,z)).re = |(fderiv ℝ (L.g s) z).det| * M.baseDensity (L.g s z)
  rw [density_slice (hh z hzi)]
  change (density (fun w => L.H z (s,w)) _ hol z).re = _
  rw [density_congr hG,abs_of_pos hp,hde]
  exact density_comp hF hdi hb

end MinimizingMotion

end
end ZilberPink.Energy.Dirichlet
