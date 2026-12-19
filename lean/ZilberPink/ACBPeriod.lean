import ZilberPink.ACBDomain
import ZilberPink.ACBDescent
import ZilberPink.DomainCoordinates

/-!
# Extending the period map on the original disk

At rational level the descended map is continuous
and pulls back relative holomorphic germs to
holomorphic germs. Stabilizers may be nontrivial.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter DomainQuotient Energy.Hermitian Energy.Hermitian.EndCover
open scoped Topology Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M d) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange d)}
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ) {p : ℂ} {r R : ℝ} {f : ℂ → X} {m : ℕ}

include hl in
theorem hodgePeriod_extension (hf : ∀ t ∈ finiteEnd p R, M.HolomorphicCurveAt f t)
    (hr : 0 < r) (hr' : r < R) (hm : 0 < m)
    (ht : (V.transportChange (ProjectiveModel.holomorphicTurn hf hr hr')).l ^ m = 1) :
    ∃ b ∈ closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)),
      let g := Function.update (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f) p b
      ContinuousAt g p ∧ ∀ S : Set (DomainQuotient Γ (V.hodgeDomain z)), (∀ᶠ t in 𝓝 p, g t ∈ S) →
        ∀ v : DomainQuotient Γ (V.hodgeDomain z) → ℂ, Holomorphic S b v → AnalyticAt ℂ (v ∘ g) p := by
  obtain ⟨B,hB,_,he⟩ := V.hodgePeriod_power_lift hs hΓ hf hr hr' hm ht
  let b := project (Γ := Γ) (B 0)
  let g := Function.update (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f) p b
  have hcont : ContinuousAt B 0 := tendsto_subtype_rng.mpr (tendsto_subtype_rng.mpr hB.continuousAt)
  have hq : ContinuousAt (project (Γ := Γ) ∘ B) 0 :=
    (V.isOpenQuotientMap_domain hs hΓ hl).continuous.continuousAt.comp hcont
  have hh : project (Γ := Γ) ∘ B =ᶠ[𝓝 0] g ∘ powerDisk p r m := by
    filter_upwards [eventually_nhdsWithin_iff.mp he] with t ht
    by_cases hn : t = 0
    · subst t
      change b = g (powerDisk p r m 0)
      rw [powerDisk_zero hm]
      simp only [g,Function.update_self]
    simp only [Function.comp_apply,g,Function.update_of_ne (powerDisk_ne hr hn)]
    exact ht hn
  have hb : b ∈ closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)) := by
    rw [V.hodgePeriodImage_eq hΓ hs]
    apply mem_closure_of_tendsto (hq.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0))
    filter_upwards [he] with t ht
    exact ⟨_,mem_univ _,ht.symm⟩
  refine ⟨b,hb,continuousAt_of_powerDisk hr hm (hq.congr_of_eventuallyEq hh.symm),?_⟩
  intro S hS v hv
  obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl
  obtain ⟨u,hu,he⟩ := (P.acts.holomorphic_at_project P.isometry
    ((P.lattice.variation hs).hodgeDomain_locallySaturated P.isometry P.normalizes hs) S (B 0) v).mp hv
  have hp : Tendsto (powerDisk p r m) (𝓝 0) (𝓝 p) := (map_nhds_powerDisk hr hm).le
  apply analyticAt_of_powerDisk hr hm
  apply (hu.comp_of_eq hB rfl).congr
  filter_upwards [hh,hcont.eventually he,hp.eventually hS] with t ht he hS
  change project (B t) = g (powerDisk p r m t) at ht
  exact (he (ht.symm ▸ hS)).trans (congrArg v ht)

end ZilberPink.Coordinates.Variation
