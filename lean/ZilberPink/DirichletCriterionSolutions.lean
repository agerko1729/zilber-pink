import ZilberPink.DirichletCriterionSheets

/-!
# Smooth dependence of solutions on a fixed covering

The free variables of the metric are the parameter and a
point of the reference cover. The spatial dependence is
tested in flat sheets. The metric extends equivariantly
across the frontier and need only be smooth and positive
near the compact truncation.
-/

namespace ZilberPink.Energy.Dirichlet

open Matrix Filter Set Hermitian Cut MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {U : Set ℂ} (B : Deformation U)
    (K : FlatMetric X ρ) (D : Set ℂ) (t : ℂ)

structure SmoothSolutions where
  H : ℂ → Ω → Mat r
  equivariant : ∀ s a p, H s (X.deck a p) = (ρ a)ᴴ * H s p * ρ a
  smooth : ∀ᶠ s in 𝓝 t, ∀ (S : Sheet X) z, z ∈ D → z ∈ S.region →
    MetricGerm (fun p : Point => H p.1 (S.lift p.2)) (s,z)
  minimum : ∀ᶠ s in 𝓝 t, ∃ M : Trial (B.covers X s) ρ (B.domains D s),
    M.Boundary (B.reference K s) ∧ M.energy = boundaryEnergy (B.reference K s) (B.domains D s) ∧
      ∀ p, X.z p ∈ D → M.value p = H s p

namespace SmoothSolutions

variable {B K D t} (L : SmoothSolutions B K D t) (S : ℂ → Sheet X)
    (hS : ∀ z ∈ X.base, z ∈ (S z).region)

def field (z : ℂ) (p : Point) := L.H p.1 ((S ((B.e t).symm z)).lift ((B.e t).symm p.2))

include hS in
theorem metric (hs : D ⊆ X.base) {z : ℂ} (hz : z ∈ B.domains D t) :
    MetricGerm (L.field S z) (t,z) := by
  obtain ⟨x,hx,rfl⟩ := hz
  have h := L.smooth.self_of_nhds (S x) x hx (hS x (hs hx))
  let g (p : Point) := (p.1,(B.e t).symm p.2)
  have hg : ContDiff ℝ ∞ g := contDiff_fst.prodMk ((B.inv t).comp contDiff_snd)
  have he : g (t,B.e t x) = (t,x) := by simp [g]
  have hf := (he.symm ▸ h : MetricGerm _ (g (t,B.e t x))).reparam hg
  unfold field
  rw [(B.e t).symm_apply_apply]
  exact hf

include hS in
theorem transition {z : ℂ} (hz : (B.e t).symm z ∈ X.base) :
    ∀ᶠ y in 𝓝 (t,z), ∃ A C : Mat r, IsUnit A.det ∧ IsUnit C.det ∧
      L.field S y.2 =ᶠ[𝓝 y] change A C (L.field S z) := by
  let f (p : Point) := (B.e t).symm p.2
  have hf : Continuous f := (B.e t).symm.continuous.comp continuous_snd
  let T := S (f (t,z))
  filter_upwards [(hf.tendsto (t,z)).eventually (T.open_region.eventually_mem (hS _ hz)),
    (hf.tendsto (t,z)).eventually (X.open_base.eventually_mem hz)] with p hp hx
  obtain ⟨a,ha⟩ := change_sheet hp (hS _ hx)
  refine ⟨(ρ a)ᴴ,ρ a,by simpa [det_conjTranspose] using unit_rep ρ a,unit_rep ρ a,?_⟩
  filter_upwards [(hf.tendsto p).eventually ha] with y hy
  change L.H y.1 ((S (f p)).lift (f y)) = (ρ a)ᴴ * L.H y.1 (T.lift (f y)) * ρ a
  rw [hy,Function.comp_apply,L.equivariant]

include hS in
theorem fixed (hc : IsClosed D) (hs : D ⊆ X.base) {z : ℂ} (hz : z ∈ frontier (B.domains D t)) :
    ∀ᶠ s in 𝓝 t, L.field S z (s,z) = L.field S z (t,z) := by
  rw [Deformation.domains,← (B.e t).image_frontier] at hz
  obtain ⟨x,hx,rfl⟩ := hz
  have hu := hc.frontier_subset hx
  let p := (S x).lift x
  have hp : X.z p = x := (S x).proj _ (hS _ (hs hu))
  have he : ∀ᶠ s in 𝓝 t, L.H s p = K.value p := by
    filter_upwards [L.minimum] with s hm
    obtain ⟨M,hM,_,hh⟩ := hm
    have hy : (B.covers X s).z p ∈ frontier (B.domains D s) := by
      rw [Deformation.domains,← (B.e s).image_frontier]
      change B.e s (X.z p) ∈ _
      rw [hp]
      exact mem_image_of_mem _ hx
    exact (hh p (hp.symm ▸ hu)).symm.trans (hM p hy)
  filter_upwards [he] with s h
  simpa only [field,Homeomorph.symm_apply_apply] using h.trans he.self_of_nhds.symm

end SmoothSolutions
end
end ZilberPink.Energy.Dirichlet
