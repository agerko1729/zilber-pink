import ZilberPink.BranchCover
import ZilberPink.BranchBoundary
import ZilberPink.ProperSingularGeometry

/-! # Algebraicity of the singular preimage for period maps with compact sets of lifts and crossing presentations -/

namespace ZilberPink.Coordinates.Variation

open Filter Set DomainQuotient
open scoped Topology
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [IrreducibleSpace X] [IrreducibleSpace Y]
    {n d r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel Y d} (V : Variation M r) (hs : M.Smooth)
    {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) (hN : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z))

include hl hQ hI hN in
theorem isClosed_singular_compactLifts_integral (hc : M.HasExactCrossingCover) (hpr : CompactLifts (V.hodgePeriodMap hΓ hs)) :
    IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ) := by
  have hc' := hc
  obtain ⟨B,U,ho,hU,f,hf,hk,hd,hb⟩ := hc'
  letI : IrreducibleSpace U := hU
  obtain ⟨y,rfl⟩ := hd z
  exact V.isClosed_singular_of_selections hs ho hf hΓ hl hQ hI hN B.smooth hk hd hc hpr
    ((V.pullback hf).selections_of_exactCrossing (z := y) hQ hI hb)

include hl in
theorem isClosed_singular_compactLifts (hc : M.HasExactCrossingCover) (hpr : CompactLifts (V.hodgePeriodMap hΓ hs)) :
    IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ) := by
  obtain ⟨R⟩ := V.exists_integralPresentation hs hΓ hl
  let W := R.lattice.variation hs
  let hΓ' := R.lattice.monodromyGroup_le hs hΓ
  have he : R.identification.homeo ∘ V.hodgePeriodMap hΓ hs = W.hodgePeriodMap hΓ' hs := funext (R.periodMap_eq hΓ)
  have hp : CompactLifts (W.hodgePeriodMap hΓ' hs) := by
    let E := R.identification.homeo
    let u := V.hodgePeriodMap hΓ hs
    rw [← he]
    change CompactLifts (E ∘ u)
    intro t ht
    have hu : E.symm t ∈ closure (range u) := map_mem_closure E.symm.continuous ht (by rintro _ ⟨x,rfl⟩;exact ⟨x,(E.symm_apply_apply _).symm⟩)
    obtain ⟨K,hK,hl⟩ := hpr _ hu
    refine ⟨K,hK,?_⟩
    filter_upwards [(E.symm.continuous.tendsto t).eventually hl] with v hv hm
    obtain ⟨y,rfl⟩ := hm
    rw [Function.comp_apply,E.symm_apply_apply] at hv
    obtain ⟨x,hx,he'⟩ := hv (mem_range_self _)
    exact ⟨x,hx,congrArg E he'⟩
  rw [R.preimage_eq hΓ]
  exact W.isClosed_singular_compactLifts_integral hs hΓ' (R.domainLevel hl) R.isometry R.integral R.normalizes hc hp

include hl in
theorem isClosed_singular_proper (hc : M.HasExactCrossingCover) (hpr : IsProperMap (V.hodgePeriodMap hΓ hs)) :
    IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ) := by
  letI := V.locallyCompactSpace_domain hs hΓ hl
  exact V.isClosed_singular_compactLifts hs hΓ hl hc (CompactLifts.of_proper hpr)

end
end ZilberPink.Coordinates.Variation

namespace ZilberPink.Coordinates

theorem properSingularGeometry : ProperSingularGeometry :=
  fun B _ V hc _ _ hΓ hl hp => V.isClosed_singular_proper B.smooth hΓ hl hc hp

end ZilberPink.Coordinates
