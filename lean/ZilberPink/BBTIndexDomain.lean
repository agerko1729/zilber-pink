import ZilberPink.BBTIndexChart
import ZilberPink.DomainCoordinates

/-!
# The holomorphic disk test in a one-dimensional Hodge domain
-/

namespace ZilberPink.Coordinates.Variation
open Set Filter Function DomainQuotient RiemannCover
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)
    (ha : V.data.a (whole X) = 1) (B : LineProjection (DomainQuotient Γ (V.hodgeDomain z)))
    (hj : ∀ y, Holomorphic univ y B.j)

include hs hg hl ha hj in
theorem exists_projection_disk (y : DomainQuotient Γ (V.hodgeDomain z)) :
    ∃ L : B.Disk y, ∀ f : DomainQuotient Γ (V.hodgeDomain z) → ℂ,
      Holomorphic univ y f ↔ AnalyticAt ℂ (f ∘ L.u) 0 := by
  obtain ⟨C,rfl⟩ := surjective_project y
  have hp : Nonempty (Parameter C 1) := by
    have h := V.exists_hodgeParameter hs C
    rw [ha] at h
    exact h
  obtain ⟨L⟩ := hp
  obtain ⟨P⟩ := V.exists_integralPresentation hs hg hl
  have hd := (P.lattice.variation hs).hodgeDomain_locallySaturated P.isometry P.normalizes hs
  let l : ℂ → Vec 1 := fun t _ => t
  have hl' (t : ℂ) : AnalyticAt ℂ l t := AnalyticAt.pi fun _ => analyticAt_id
  have hr : AnalyticAt ℂ (fun u : Vec 1 => u 0) 0 := analyticAt_pi_iff.mp analyticAt_id 0
  have he (u : Vec 1) : l (u 0) = u := by funext i;fin_cases i;rfl
  let g := L.toQuotient Γ ∘ l
  have h₀ : g 0 = project C := congrArg project L.center
  have h (f : DomainQuotient Γ (V.hodgeDomain z) → ℂ) :
      Holomorphic univ (project C) f ↔ AnalyticAt ℂ (f ∘ g) 0 := by
    rw [L.holomorphic_univ_iff_of_identification P.acts P.isometry hd]
    constructor
    · exact fun ht => ht.comp_of_eq (hl' 0) rfl
    intro ht
    refine (ht.comp_of_eq hr rfl).congr (.of_forall fun u => ?_)
    exact congrArg (f ∘ L.toQuotient Γ) (he u)
  have hc : ∀ᶠ t in 𝓝 0, ContinuousAt g t := by
    filter_upwards [(hl' 0).continuousAt.eventually L.analytic.eventually_analyticAt] with t ht
    have hu : ContinuousAt L.lift (l t) := tendsto_subtype_rng.mpr (tendsto_subtype_rng.mpr ht.continuousAt)
    exact (P.identification.left.continuous.continuousAt.comp hu).comp (hl' t).continuousAt
  have hm : map g (𝓝 0) = 𝓝 (project C) := by
    apply le_antisymm (h₀ ▸ hc.self_of_nhds.tendsto)
    intro U hU
    have hU' : (L.toQuotient Γ ⁻¹' U) ∈ 𝓝 0 := by
      filter_upwards [hr.continuousAt.eventually (show ∀ᶠ t in 𝓝 0, g t ∈ U from hU)] with u hu
      change L.toQuotient Γ (l (u 0)) ∈ U at hu
      rwa [he] at hu
    exact mem_of_superset (L.covers_of_identification P.identification P.isometry hd hU')
      (image_preimage_subset _ _)
  exact ⟨⟨g,h₀,hc,hm,(h B.j).mp (hj _)⟩,h⟩

end
end ZilberPink.Coordinates.Variation
