import ZilberPink.GOTransport
import ZilberPink.CFConclusion

/-!
# Period geometry under dense restriction

The real domain, the closure of the period image, and its
relative singular classes agree with those of the extension
at any common level containing the extended monodromy.
-/

namespace ZilberPink.Coordinates

open Set Filter
open scoped Topology

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
    [IrreducibleSpace X] [IrreducibleSpace T] {n m r : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : T → X}

namespace ProjectiveModel.RegularInCharts

variable (hf : N.RegularInCharts M f)

omit [IrreducibleSpace X] [IrreducibleSpace T] in
theorem denseRange_of_points (hd : DenseRange hf.onPoints) : DenseRange f := by
  intro x
  apply map_mem_closure M.continuous_value (hd (M.point x))
  rintro _ ⟨u, rfl⟩
  exact ⟨N.value u, rfl⟩

theorem denseRange_onPoints (ho : IsOpen (range f)) : DenseRange hf.onPoints := by
  have hn : ¬ ((whole X) : Set X) ⊆ (range f)ᶜ := by
    obtain ⟨t⟩ := (inferInstance : Nonempty T)
    exact fun h => h (mem_univ (f t)) ⟨t, rfl⟩
  have he := M.closure_diff ho.isClosed_compl hn
  have hsub : M.value ⁻¹' (((whole X) : Set X) \ (range f)ᶜ) ⊆ range hf.onPoints := by
    intro x hx
    obtain ⟨t, ht⟩ := not_not.mp hx.2
    exact ⟨N.point t, congrArg M.point ht⟩
  intro x
  exact closure_mono hsub (he.symm ▸ mem_univ (M.value x))

end ProjectiveModel.RegularInCharts

namespace Variation

variable (V : Variation M r) (hf : N.RegularInCharts M f) (hs : M.Smooth) (ht : N.Smooth)
    {z : T} {Γ : Subgroup (RationalChange r)}

include hs ht in
theorem pullback_hodgeDomain (hd : DenseRange f) (z : T) :
    (V.pullback hf).hodgeDomain z = V.hodgeDomain (f z) := by
  unfold hodgeDomain
  rw [V.pullback_genericGroup hf hs ht hd z]
  rfl

theorem pullback_domainLevel_iff (hd : DenseRange f) (z : T) (Γ : Subgroup (RationalChange r)) :
    (V.pullback hf).DomainLevel ht z Γ ↔ V.DomainLevel hs (f z) Γ := by
  have he : (V.pullback hf).integralGenericGroup ht z = V.integralGenericGroup hs (f z) := by
    ext e
    simp only [mem_integralGenericGroup, V.pullback_genericGroup hf hs ht hd z]
  unfold DomainLevel PreservesDomain
  rw [he, V.pullback_hodgeDomain hf hs ht hd z]
  rfl

variable (hΓ : V.monodromyGroup (f z) ≤ Γ) (hΓ' : (V.pullback hf).monodromyGroup z ≤ Γ)

theorem pullback_polarizedPeriodMap (x : N.Points) :
    (V.pullback hf).polarizedPeriodMap hΓ' x = V.polarizedPeriodMap hΓ (hf.onPoints x) := by
  apply PolarizedQuotient.forget_injective Γ
  exact ((V.pullback hf).forget_polarizedPeriodMap hΓ' x).trans
    ((V.pullback_chosenPeriodMap hf hΓ hΓ' (N.value x)).trans (V.forget_polarizedPeriodMap hΓ _).symm)

include hs in
theorem pullback_domainPeriodImage_closure (hd : DenseRange hf.onPoints) :
    closure ((V.pullback hf).domainPeriodImage hΓ' (V.hodgeDomain (f z)) (whole T)) =
      closure (V.domainPeriodImage hΓ (V.hodgeDomain (f z)) (whole X)) := by
  let W := V.pullback hf
  let D := V.hodgeDomain (f z)
  have hm : ∀ x, W.polarizedPeriodMap hΓ' x ∈ PolarizedQuotient.mk Γ '' D := by
    intro x
    rw [V.pullback_polarizedPeriodMap hf hΓ hΓ']
    exact V.period_mem_hodgeDomain hΓ hs _
  have he : W.domainPeriodMap hΓ' D hm = V.hodgePeriodMap hΓ hs ∘ hf.onPoints := by
    funext x
    exact Subtype.ext (V.pullback_polarizedPeriodMap hf hΓ hΓ' x)
  rw [W.domainPeriodImage_eq_image hΓ' D hm, V.hodgePeriodImage_eq hΓ hs, he]
  change closure ((V.hodgePeriodMap hΓ hs ∘ hf.onPoints) '' univ) = closure (V.hodgePeriodMap hΓ hs '' univ)
  refine Subset.antisymm (closure_mono ?_) (closure_minimal ?_ isClosed_closure)
  · rintro _ ⟨x, _, rfl⟩
    exact ⟨hf.onPoints x, mem_univ _, rfl⟩
  rintro _ ⟨x, _, rfl⟩
  apply map_mem_closure (V.continuous_hodgePeriodMap hΓ hs) (hd x)
  rintro _ ⟨y, rfl⟩
  exact ⟨y, mem_univ _, rfl⟩

include hs ht in
theorem pullback_hodgeSingular (hd : DenseRange hf.onPoints) :
    (V.pullback hf).hodgeSingular hΓ' = V.hodgeSingular hΓ := by
  unfold hodgeSingular
  rw [V.pullback_hodgeDomain hf hs ht (hf.denseRange_of_points hd) z]
  unfold domainSingular
  rw [V.pullback_domainPeriodImage_closure hf hs hΓ hΓ' hd]
  rfl

include hs ht in
theorem pullback_domainSingular_preimage (hd : DenseRange hf.onPoints) :
    (V.pullback hf).chosenPeriodMap hΓ' ⁻¹' (V.pullback hf).hodgeSingular hΓ' =
      f ⁻¹' (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ) := by
  ext t
  rw [mem_preimage, mem_preimage, mem_preimage, V.pullback_hodgeSingular hf hs ht hΓ hΓ' hd,
    V.pullback_chosenPeriodMap hf hΓ hΓ']
  rfl

include hs ht in
theorem pullback_domainGeometry (hd : DenseRange hf.onPoints) (hg : V.DomainGeometry hΓ) :
    (V.pullback hf).DomainGeometry hΓ' := by
  refine ⟨V.pullback_closedTransported hf hg.1, ?_⟩
  rw [V.pullback_domainSingular_preimage hf hs ht hΓ hΓ' hd]
  refine ⟨hg.2.1.preimage hf.continuous, fun he => hg.2.2 ?_⟩
  have hsub : range f ⊆ V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ := by
    rintro _ ⟨t, rfl⟩
    exact he.ge (mem_univ t)
  exact eq_univ_of_forall fun x => closure_minimal hsub hg.2.1 (hf.denseRange_of_points hd x)

include hs hΓ in
theorem domainGeometry_of_compact_extension (ho : IsOpen (range f)) (hk : M.ClassicallyCompact)
    (hl : (V.pullback hf).DomainLevel ht z Γ) : (V.pullback hf).DomainGeometry hΓ' := by
  have hd := hf.denseRange_onPoints ho
  exact V.pullback_domainGeometry hf hs ht hΓ hΓ' hd (V.domainGeometry_compact hs hΓ
    ((V.pullback_domainLevel_iff hf hs ht (hf.denseRange_of_points hd) z Γ).mp hl) hk)

end Variation
end ZilberPink.Coordinates
