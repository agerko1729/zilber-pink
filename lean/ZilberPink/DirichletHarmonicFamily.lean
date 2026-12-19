import ZilberPink.DirichletHarmonicMetric

/-!
# A parameter-dependent Dirichlet problem in fixed sheets

The reference metric prescribes boundary values in the original
coordinates. The tension is evaluated in the moved coordinates.
-/

namespace ZilberPink.Energy.Dirichlet

open Matrix Set Filter Hermitian Cut
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {U : Set ℂ} (B : Deformation U)
    (K : FlatMetric X ρ) (S : Set ℂ) (t : ℂ)

structure HarmonicSolutions where
  H : ℂ → Ω → Mat r
  equivariant : ∀ s a p, H s (X.deck a p) = (ρ a)ᴴ * H s p * ρ a
  smooth : ∀ᶠ s in 𝓝 t, ∀ (L : Sheet X) z, z ∈ S → z ∈ L.region →
    MetricGerm (fun p : Point => H p.1 (L.lift p.2)) (s,z)
  boundary : ∀ᶠ s in 𝓝 t, ∀ p, X.z p ∈ frontier S → H s p = K.value p
  harmonic : ∀ᶠ s in 𝓝 t, ∀ (L : Sheet X) z, z ∈ interior S → z ∈ L.region →
    tension (H s ∘ L.lift ∘ (B.e s).symm) (B.e s z) = 0

namespace HarmonicSolutions

variable {B K S t} (M : HarmonicSolutions B K S t)

private def back {e : ℂ ≃ₜ ℂ} (L : Sheet (moveCover X e)) : Sheet X where
  region := e ⁻¹' L.region
  open_region := L.open_region.preimage e.continuous
  lift := L.lift ∘ e
  cont := L.cont.comp e.continuous.continuousOn (fun _ h => h)
  proj _ hz := e.injective (L.proj _ hz)

omit [Group F] in
private theorem back_eq {e : ℂ ≃ₜ ℂ} (L : Sheet (moveCover X e)) :
    (back L).lift ∘ e.symm = L.lift := by
  funext x
  exact congrArg L.lift (e.apply_symm_apply x)

theorem moving : ∀ᶠ s in 𝓝 t, ∃ H : HarmonicMetric (B.covers X s) ρ (B.domains S s),
    H.value = M.H s ∧ H.trial.Boundary (B.reference K s) := by
  filter_upwards [M.smooth,M.boundary,M.harmonic] with s hm hb hh
  have hM (L : Sheet (B.covers X s)) (z : ℂ) (hz : z ∈ B.domains S s) (hl : z ∈ L.region) :
      MetricGerm (M.H s ∘ L.lift) z := by
    obtain ⟨x,hx,rfl⟩ := hz
    have ht := (hm (back L) x hx hl).spa
    have he : MetricGerm (M.H s ∘ (back L).lift) ((B.e s).symm (B.e s x)) := by
      rw [(B.e s).symm_apply_apply]
      exact ht
    have h := he.reparam (B.inv s)
    rwa [Function.comp_assoc,back_eq] at h
  have hH (L : Sheet (B.covers X s)) (z : ℂ) (hz : z ∈ interior (B.domains S s)) (hl : z ∈ L.region) :
      tension (M.H s ∘ L.lift) z = 0 := by
    rw [Deformation.domains,← (B.e s).image_interior] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    simpa only [back_eq] using hh (back L) x hx hl
  let H : HarmonicMetric (B.covers X s) ρ (B.domains S s) := ⟨M.H s,M.equivariant s,hM,hH⟩
  refine ⟨H,rfl,fun p hp => hb p ?_⟩
  rw [Deformation.domains,← (B.e s).image_frontier] at hp
  obtain ⟨x,hx,he⟩ := hp
  have heq : x = X.z p := (B.e s).injective he
  exact heq ▸ hx

end HarmonicSolutions
end
end ZilberPink.Energy.Dirichlet
