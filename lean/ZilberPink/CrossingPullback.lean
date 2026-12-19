import ZilberPink.CrossingGeometry
import ZilberPink.SPModelObj

/-!
# Period-image closure after a regular surjection

The compactification and the coordinate divisors can be
provided on a smooth model dominating the original base.
-/

namespace ZilberPink.Coordinates

open Set DomainQuotient

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n r m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m}

def ProjectiveModel.HasCrossingCover (M : ProjectiveModel X n) : Prop :=
  ∃ (B : ModelObj) (U : Set B.X) (ho : IsOpen U) (_ : IrreducibleSpace U)
    (f : U → X) (_ : (B.M.restrictOpen ho).RegularInCharts M f),
      B.M.ClassicallyCompact ∧ Function.Surjective f ∧ B.M.CoordinateBoundary U

theorem ProjectiveModel.CoordinateBoundary.hasCrossingCover [IrreducibleSpace X]
    {U : Set X} [IrreducibleSpace U] (h : M.CoordinateBoundary U) (ho : IsOpen U)
    (hs : M.Smooth) (hk : M.ClassicallyCompact) :
    (M.restrictOpen ho).HasCrossingCover :=
  ⟨⟨X,n,M,hs⟩,U,ho,inferInstance,id,(M.restrictOpen ho).regular_id,hk,Function.surjective_id,h⟩

namespace Variation

variable [IrreducibleSpace X] [IrreducibleSpace T] (V : Variation M r) (hs : M.Smooth)
    {Γ : Subgroup (RationalChange r)}

private def AlgebraicAtCompactValues {z : X} (hΓ : V.monodromyGroup z ≤ Γ)
    (D : Set (polarizedFrames V.weight V.label (V.Q z))) : Prop :=
  ∀ (hm : ∀ x, V.polarizedPeriodMap hΓ x ∈ PolarizedQuotient.mk Γ '' D)
    (A K : Set (DomainQuotient Γ D)), AnalyticSubset A → IsCompact K →
    A ∩ range (V.domainPeriodMap hΓ D hm) ⊆ K →
    IsClosed ((V.domainPeriodMap hΓ D hm ∘ M.point) ⁻¹' A)

include hs in
private theorem compactValues_of_surjective {f : T → X} (hf : N.RegularInCharts M f)
    (ht : N.Smooth) (hd : Function.Surjective f) {z : T} (hΓ : V.monodromyGroup (f z) ≤ Γ)
    (hΓ' : (V.pullback hf).monodromyGroup z ≤ Γ)
    (h : (V.pullback hf).AlgebraicAtCompactValues hΓ' ((V.pullback hf).hodgeDomain z)) :
    V.AlgebraicAtCompactValues hΓ (V.hodgeDomain (f z)) := by
  rw [V.pullback_hodgeDomain hf hs ht hd.denseRange z] at h
  intro hm A K ha hk hA
  let W := V.pullback hf
  let D := V.hodgeDomain (f z)
  have hm' : ∀ x, W.polarizedPeriodMap hΓ' x ∈ PolarizedQuotient.mk Γ '' D := by
    intro x
    rw [V.pullback_polarizedPeriodMap hf hΓ hΓ']
    exact hm _
  have he : W.domainPeriodMap hΓ' D hm' = V.domainPeriodMap hΓ D hm ∘ hf.onPoints := by
    funext x
    exact Subtype.ext (V.pullback_polarizedPeriodMap hf hΓ hΓ' x)
  have hu : A ∩ range (W.domainPeriodMap hΓ' D hm') ⊆ K := by
    rw [he]
    exact fun _ ⟨ha,x,hx⟩ => hA ⟨ha,_,hx⟩
  have hp : IsClosed ((W.domainPeriodMap hΓ' D hm' ∘ N.point) ⁻¹' A) := h hm' A K ha hk hu
  rw [he] at hp
  have hz : IsClosed (M.value ⁻¹' ((V.domainPeriodMap hΓ D hm ∘ M.point) ⁻¹' A)) :=
    ha.1.preimage (V.continuous_domainPeriodMap hΓ D hm hs)
  exact (hf.isClosed_iff_preimage hd hz).mpr hp

variable {z : X} (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ) (hc : M.HasCrossingCover)

include hs hl hc

theorem analyticPeriodClosure_of_crossing_cover : V.AnalyticPeriodClosure hΓ := by
  obtain ⟨B,U,ho,_,f,hf,hk,hd,hb⟩ := hc
  obtain ⟨w,rfl⟩ := hd z
  have ht := B.M.smooth_restrictOpen ho B.smooth
  have hΓ' := (V.pullback_monodromyGroup_le hf w).trans hΓ
  have hl' := (V.pullback_domainLevel_iff hf hs ht hd.denseRange w Γ).mpr hl
  exact (V.analyticPeriodClosure_iff_pullback hs hf ht hd.denseRange hΓ hΓ').mpr
    ((V.pullback hf).analyticPeriodClosure_of_crossing ht hΓ' hl' B.smooth hk hb)

theorem singular_proper_of_crossing_cover : V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ ≠ univ :=
  V.domainSingular_preimage_ne_univ_of_analytic hs hΓ hl (V.analyticPeriodClosure_of_crossing_cover hs hΓ hl hc).1

private theorem compactValues_of_crossing_cover : V.AlgebraicAtCompactValues hΓ (V.hodgeDomain z) := by
  obtain ⟨B,U,ho,_,f,hf,hk,hd,hb⟩ := hc
  obtain ⟨w,rfl⟩ := hd z
  have ht := B.M.smooth_restrictOpen ho B.smooth
  have hΓ' := (V.pullback_monodromyGroup_le hf w).trans hΓ
  have hl' := (V.pullback_domainLevel_iff hf hs ht hd.denseRange w Γ).mpr hl
  apply V.compactValues_of_surjective hs hf ht hd hΓ hΓ'
  intro hm A K ha hK hA
  exact (V.pullback hf).isClosed_preimage_of_crossing ht hΓ' hl' B.smooth hk hb ha hK hA

theorem isClosed_preimage_of_crossing_cover {A K : Set (DomainQuotient Γ (V.hodgeDomain z))}
    (ha : AnalyticSubset A) (hk : IsCompact K) (hw : A ∩ range (V.hodgePeriodMap hΓ hs) ⊆ K) :
    IsClosed ((V.hodgePeriodMap hΓ hs ∘ M.point) ⁻¹' A) :=
  V.compactValues_of_crossing_cover hs hΓ hl hc _ A K ha hk hw

theorem isClosed_domain_fiber_of_crossing_cover (b : FlagQuotient V.label Γ) :
    IsClosed (V.chosenPeriodMap hΓ ⁻¹' {b}) := by
  by_cases he : b ∈ range (V.chosenPeriodMap hΓ)
  · obtain ⟨x,rfl⟩ := he
    let a := V.hodgePeriodMap hΓ hs (M.point x)
    have h : V.chosenPeriodMap hΓ ⁻¹' {V.chosenPeriodMap hΓ x} =
        (V.hodgePeriodMap hΓ hs ∘ M.point) ⁻¹' {a} := by
      ext y
      exact (V.hodgePeriodMap_eq_iff hs hΓ y x).symm
    rw [h]
    exact V.isClosed_preimage_of_crossing_cover hs hΓ hl hc (V.analytic_domain_singleton hs hΓ hl a)
      isCompact_singleton inter_subset_left
  rw [show V.chosenPeriodMap hΓ ⁻¹' {b} = ∅ from subset_empty_iff.mp fun y hy => (he ⟨y,hy⟩).elim]
  exact isClosed_empty

end Variation
end ZilberPink.Coordinates
