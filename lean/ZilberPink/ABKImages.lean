import ZilberPink.ABKPaths
import ZilberPink.GOExtension

/-!
# Period geometry detected on a smaller source

A regular map which meets every period class up to parallel transport
already detects the generic group and the entire chosen period image.
The regular map need not be dominant.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
    [IrreducibleSpace X] [IrreducibleSpace T] {n m r : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} (V : Variation M r)
    {f : T → X} (hf : N.RegularInCharts M f)

/-- Every filtration occurs in the range of the map up to transport. -/
def MeetsPeriods (f : T → X) : Prop :=
  ∀ x : X, ∃ t : T, V.SamePeriodAlongPath x (f t)

namespace MeetsPeriods

variable {V} (h : V.MeetsPeriods f) (hs : M.Smooth) (ht : N.Smooth)

include h hs ht in
theorem group_eq (z : T) : (V.pullback hf).genericGroup z = V.genericGroup (f z) := by
  letI := N.pathConnected_points
  let W := V.pullback hf
  obtain ⟨x, _, hx⟩ := (V.group_isGreatest (whole X)).1
  obtain ⟨u, hu⟩ := h x
  have hv : V.dimPointLie (f u) = V.data.g (whole X) := hu.dim_eq.symm.trans hx
  have hw : W.dimPointLie u = W.data.g (whole T) := by
    refine le_antisymm ((W.group_isGreatest (whole T)).2 ⟨u, mem_univ _, rfl⟩) ?_
    obtain ⟨v, _, he⟩ := (W.group_isGreatest (whole T)).1
    rw [← he]
    change V.dimPointLie (f v) ≤ V.dimPointLie (f u)
    rw [hv]
    exact (V.group_isGreatest (whole X)).2 ⟨f v, mem_univ _, rfl⟩
  let γ := PathConnectedSpace.somePath (N.point u) (N.point z)
  rw [W.genericGroup_eq_transport ht hw γ, V.genericGroup_eq_transport hs hv (hf.onPath γ),
    V.pullback_transportChange hf γ]
  rfl

include h hs ht in
theorem domain_eq (z : T) : (V.pullback hf).hodgeDomain z = V.hodgeDomain (f z) := by
  unfold hodgeDomain
  rw [h.group_eq hf hs ht z]
  rfl

include h in
theorem level_iff (z : T) (Γ : Subgroup (RationalChange r)) :
    (V.pullback hf).DomainLevel ht z Γ ↔ V.DomainLevel hs (f z) Γ := by
  have he : (V.pullback hf).integralGenericGroup ht z = V.integralGenericGroup hs (f z) := by
    ext e
    simp only [mem_integralGenericGroup, h.group_eq hf hs ht z]
  unfold DomainLevel PreservesDomain
  rw [he, h.domain_eq hf hs ht z]
  rfl

variable {z : T} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup (f z) ≤ Γ)
    (hΓ' : (V.pullback hf).monodromyGroup z ≤ Γ)

include h in
theorem chosen_image_eq :
    (V.pullback hf).chosenPeriodMap hΓ' '' univ = V.chosenPeriodMap hΓ '' univ := by
  apply Subset.antisymm
  · rintro _ ⟨x, _, rfl⟩
    exact ⟨f x, mem_univ _, (V.pullback_chosenPeriodMap hf hΓ hΓ' x).symm⟩
  rintro _ ⟨x, _, rfl⟩
  obtain ⟨t, ht⟩ := h x
  exact ⟨t, mem_univ _, (V.pullback_chosenPeriodMap hf hΓ hΓ' t).trans (ht.chosen_eq hΓ).symm⟩

include h in
theorem domain_image_eq :
    (V.pullback hf).domainPeriodImage hΓ' (V.hodgeDomain (f z)) (whole T) =
      V.domainPeriodImage hΓ (V.hodgeDomain (f z)) (whole X) := by
  apply congrArg (fun A => Subtype.val ⁻¹' (PolarizedQuotient.forget Γ ⁻¹' A))
    (h.chosen_image_eq hf hΓ hΓ')

include h hs ht in
theorem singular_eq : (V.pullback hf).hodgeSingular hΓ' = V.hodgeSingular hΓ := by
  unfold hodgeSingular
  rw [h.domain_eq hf hs ht z]
  unfold domainSingular
  rw [h.domain_image_eq hf hΓ hΓ']
  rfl

end MeetsPeriods
end ZilberPink.Coordinates.Variation
