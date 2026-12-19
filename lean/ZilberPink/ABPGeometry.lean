import ZilberPink.ABPTensor

/-!
# Period geometry under regular surjections

The period-domain conditions can be checked after any regular
surjection between smooth irreducible models. A compact extension
of the pullback suffices even if the original system does not
extend across a chosen boundary.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
    [IrreducibleSpace X] [IrreducibleSpace T] {n m r : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} (V : Variation M r)
    {f : T → X} (hf : N.RegularInCharts M f) (ho : Function.Surjective f)
    (hs : M.Smooth) (ht : N.Smooth) {Γ : Subgroup (RationalChange r)}

include ho ht in
theorem domainGeometry_iff_pullback {z : T} (hΓ : V.monodromyGroup (f z) ≤ Γ)
    (hΓ' : (V.pullback hf).monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs (f z) Γ) :
    V.DomainGeometry hΓ ↔ (V.pullback hf).DomainGeometry hΓ' := by
  have hd := hf.denseRange_onPoints_of_dense ho.denseRange
  refine ⟨V.pullback_domainGeometry hf hs ht hΓ hΓ' hd, ?_⟩
  rintro ⟨h₁,h₂,h₃⟩
  rw [V.pullback_domainSingular_preimage hf hs ht hΓ hΓ' hd] at h₂ h₃
  exact ⟨(V.closedTransported_iff_pullback hf ho hs.2).mpr h₁,
    (hf.isClosed_iff_preimage ho (V.isClosed_domainSingular_preimage_classical hs hΓ hl)).mpr h₂,
    fun he => h₃ (by rw [he,preimage_univ])⟩

include ho ht in
theorem domainGeometry_of_pullback_extension (he : (V.pullback hf).HasCompactExtension)
    {z : X} (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ) :
    V.ClosedTensorOrbits ∧ V.DomainGeometry hΓ := by
  refine ⟨(V.closedTensorOrbits_iff_pullback hf ho hs.2).mpr
    ((V.pullback hf).closedTensorOrbits_of_extension he), ?_⟩
  obtain ⟨w,rfl⟩ := ho z
  have hΓ' := (V.pullback_monodromyGroup_le hf w).trans hΓ
  apply (V.domainGeometry_iff_pullback hf ho hs ht hΓ hΓ' hl).mpr
  exact (V.pullback hf).domainGeometry_of_extension ht he hΓ'
    ((V.pullback_domainLevel_iff hf hs ht ho.denseRange w Γ).mpr hl)

end ZilberPink.Coordinates.Variation
