import ZilberPink.PeriodCompanion

/-!
# Passing through a regular parametrization with dense image
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

namespace Variation

variable [IrreducibleSpace X] [IrreducibleSpace T] (V : Variation M r) {f : T → X}
    (hf : N.RegularInCharts M f) (hs : M.Smooth) (ht : N.Smooth) (hd : DenseRange f)
    {z : T} (hΓ : V.monodromyGroup (f z) ≤ Γ) (hΓ' : (V.pullback hf).monodromyGroup z ≤ Γ)
include hs ht hd

theorem hasPeriodCompanion_of_pullback (h : (V.pullback hf).HasPeriodCompanion hΓ') :
    V.HasPeriodCompanion hΓ := by
  unfold HasPeriodCompanion at h
  rw [V.pullback_hodgeSingular hf hs ht hΓ hΓ' (hf.denseRange_onPoints_of_dense hd),
    V.pullback_hodgeDomain hf hs ht hd z] at h
  obtain ⟨B,L,g,hg,t,hq,q,hd',hp,he,hc⟩ := h
  exact ⟨B,L,f ∘ g,hf.comp hg,t,hq,q,hd.comp hd' hf.continuous,hp,
    fun u => (he u).trans (V.pullback_polarizedPeriodMap hf hΓ hΓ' _),hc⟩

theorem proper_pullback_companion (hp : IsProperMap (V.hodgePeriodMap hΓ hs))
    (hc : V.DomainGeometry hΓ) :
    (V.pullback hf).HasPeriodCompanion hΓ' := by
  unfold HasPeriodCompanion
  rw [V.pullback_hodgeSingular hf hs ht hΓ hΓ' (hf.denseRange_onPoints_of_dense hd),
    V.pullback_hodgeDomain hf hs ht hd z]
  refine ⟨⟨X,n,M,hs⟩,⟨T,m,N,ht⟩,id,N.regular_id,f,hf,V.hodgePeriodMap hΓ hs,
    surjective_id.denseRange,hp,fun u => (V.pullback_polarizedPeriodMap hf hΓ hΓ' (N.point u)).symm,?_,V,hc.1,?_⟩
  · change IsClosed {y | PolarizedQuotient.forget Γ (V.polarizedPeriodMap hΓ (M.point y)) ∈ V.hodgeSingular hΓ}
    simp only [V.forget_polarizedPeriodMap]
    exact hc.2.1
  intro y
  change GroupWitness V.weight (V.Q (f z)) (PolarizedQuotient.forget Γ (V.polarizedPeriodMap hΓ (M.point y))) _ _
  rw [V.forget_polarizedPeriodMap]
  exact V.groupWitness hΓ y

end Variation

end
end ZilberPink.Coordinates
