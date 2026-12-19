import ZilberPink.DirichletCriterionSheets

/-!
# Smooth harmonic metrics along a compact truncation

Smoothness and positivity are tested locally up to the
boundary. The differential equation is imposed in the interior.
-/

namespace ZilberPink.Energy.Dirichlet

open Matrix Set Filter Hermitian
open scoped Topology Matrix.Norms.Frobenius ComplexOrder ContDiff
noncomputable section

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    (X : FlatCover F Ω) (ρ : F →* Mat r) (S : Set ℂ)

structure HarmonicMetric where
  value : Ω → Mat r
  equivariant : ∀ a p, value (X.deck a p) = (ρ a)ᴴ * value p * ρ a
  metric : ∀ (L : Sheet X) z, z ∈ S → z ∈ L.region → MetricGerm (value ∘ L.lift) z
  harmonic : ∀ (L : Sheet X) z, z ∈ interior S → z ∈ L.region → tension (value ∘ L.lift) z = 0

namespace HarmonicMetric

variable {X ρ S} (H : HarmonicMetric X ρ S)

omit [Group F] in
private theorem nearby_self (T : Sheet X) (p : Ω) (hp : X.z p ∈ T.region) (he : T.lift (X.z p) = p) :
    ∀ᶠ q in 𝓝 p, T.lift (X.z q) = q := by
  have hz : Continuous X.z := continuous_subtype_val.comp X.cover.continuous
  have hc := (T.cont _ hp).continuousAt (T.open_region.mem_nhds hp)
  have ht : Tendsto (T.lift ∘ X.z) (𝓝 p) (𝓝 p) := by
    simpa only [Function.comp_apply,he] using (hc.comp hz.continuousAt).tendsto
  obtain ⟨V,hv,hi⟩ := isLocallyInjective_iff_nhds.mp X.cover.isLocalHomeomorph.isLocallyInjective p
  filter_upwards [hv,ht.eventually hv,hz.continuousAt.eventually (T.open_region.mem_nhds hp)] with q hq hh hy
  exact hi hh hq (Subtype.ext (T.proj _ hy))

def trial : Trial X ρ S where
  value := H.value
  pos p hp := by
    obtain ⟨T,ht,he⟩ := exists_sheet_at (X := X) p
    simpa only [Function.comp_apply,he] using (H.metric T _ hp ht).positive.self_of_nhds
  localForm p := H.value ∘ (exists_sheet_at (X := X) p).choose.lift
  smooth p hp := (H.metric _ _ hp (exists_sheet_at (X := X) p).choose_spec.1).smooth.at.of_le (by simp)
  agrees p _ := by
    obtain ⟨ht,he⟩ := (exists_sheet_at (X := X) p).choose_spec
    exact (nearby_self _ p ht he).mono fun _ h _ => congrArg H.value h.symm
  equivariant a p _ := H.equivariant a p

end HarmonicMetric
end
end ZilberPink.Energy.Dirichlet
