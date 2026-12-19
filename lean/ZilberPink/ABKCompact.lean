import ZilberPink.ABKImages
import ZilberPink.BoundaryFlags

/-!
# Testing noncompact period geometry on a compact source

Suppose each point can be matched by parallel transport to the value
of a regular map from a compact source. A Zariski continuous choice
of matching point suffices for tensor closedness and the singular
preimage. The match need not be a deformation retraction.
-/

namespace ZilberPink.Coordinates.Variation

open Set Tensor

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m r : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {V : Variation M r}

theorem SamePeriodAlongPath.orbit_iff {x y : X} (h : V.SamePeriodAlongPath x y)
    (i : X) {l k : ℕ} (v : Word r l k → ℂ) :
    x ∈ V.orbitLocus i v ↔ y ∈ V.orbitLocus i v := by
  obtain ⟨γ, he⟩ := h
  rw [V.mem_orbitLocus_iff (V.covers x), V.mem_orbitLocus_iff (V.covers y)]
  have hx := V.polarized x x (V.covers x)
  have hy := V.polarized y y (V.covers y)
  apply balanced_copy_iff_of_isometry hx.basis hy.basis (V.transportChange γ)
    (V.transportChange_integral γ) (V.transportChange_isometry γ)
  exact fun p => (columnSpace_mul ..).symm.trans ((V.polarized_transportedFrame γ).piece_eq_of_step_eq hy he p)

variable [IrreducibleSpace T] (V)
    {f : T → X} {q : X → T} (hf : N.RegularInCharts M f) (hq : Continuous q)
    (h : ∀ x, V.SamePeriodAlongPath x (f (q x))) (ht : N.Smooth) (hk : N.ClassicallyCompact)

include hf hq h ht hk in
theorem isClosed_orbitLocus_of_compact_match (i : X) {l k : ℕ} {v : Word r l k → ℂ}
    (hv : IntegralVec v) : IsClosed (V.orbitLocus i v) := by
  let A := V.orbitLocus i v
  have ha : N.PlotAnalyticSet (f ⁻¹' A) := fun hg => V.analytic_orbitLocus i hv (hf.preservesPlots hg)
  have he : A = q ⁻¹' (f ⁻¹' A) := Set.ext fun x => (h x).orbit_iff i v
  change IsClosed A
  rw [he]
  exact (ha.isClosed_of_projective hk.projective ht.2).preimage hq

include hf hq h ht hk in
theorem closedTensorOrbits_of_compact_match : V.ClosedTensorOrbits :=
  fun i _ _ _ _ _ hv _ _ => V.isClosed_orbitLocus_of_compact_match hf hq h ht hk i hv

include hf hq h ht hk in
theorem domainGeometry_of_compact_match [IrreducibleSpace X] (hs : M.Smooth)
    {z : T} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup (f z) ≤ Γ)
    (hl : V.DomainLevel hs (f z) Γ) : V.DomainGeometry hΓ := by
  let W := V.pullback hf
  have hΓ' : W.monodromyGroup z ≤ Γ := (V.pullback_monodromyGroup_le hf z).trans hΓ
  have hm : V.MeetsPeriods f := fun x => ⟨q x, h x⟩
  have hg := W.domainGeometry_compact ht hΓ' ((hm.level_iff hf hs ht z Γ).mpr hl) hk
  have he := hm.singular_eq hf hs ht hΓ hΓ'
  let A := W.chosenPeriodMap hΓ' ⁻¹' W.hodgeSingular hΓ'
  let B := V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ
  have h₁ : A = f ⁻¹' B := by
    ext t
    simp only [A, B, mem_preimage, W, he, V.pullback_chosenPeriodMap hf hΓ hΓ']
    rfl
  have h₂ : B = q ⁻¹' A := by
    rw [h₁]
    ext x
    simp only [B, mem_preimage]
    rw [(h x).chosen_eq hΓ]
  refine ⟨V.closedTransported_of_tensorOrbits (V.closedTensorOrbits_of_compact_match hf hq h ht hk), ?_, ?_⟩
  · change IsClosed B
    rw [h₂]
    exact hg.2.1.preimage hq
  · intro hb
    apply hg.2.2
    change A = univ
    rw [h₁, show B = univ from hb, preimage_univ]

end ZilberPink.Coordinates.Variation
