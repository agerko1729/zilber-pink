import ZilberPink.ProperSingularExtension

/-!
# Descent after a regular surjection with torsion-free monodromy
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

/-- The cover may depend on the variation. The group defining the
    arithmetic quotient need not be torsion-free. -/
def Variation.FreePullback (V : Variation M r) : Prop :=
  ∃ (B : ModelObj) (f : B.X → X) (hf : B.M.RegularInCharts M f),
    Surjective f ∧ ∀ (x : B.X) (e : RationalChange r),
      e ∈ (V.pullback hf).monodromyGroup x → IsOfFinOrder e → e = 1

variable [IrreducibleSpace X] (V : Variation M r) (hs : M.Smooth)
    (hp : ProperSingularGeometry) (hc : CrossingPresentations)
    {z : X} (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)

include hp hc hs hl

theorem Variation.domainGeometry_of_free
    (hfree : ∀ e ∈ V.monodromyGroup z, IsOfFinOrder e → e = 1) :
    V.DomainGeometry hΓ := by
  obtain ⟨B,U,ho,hi,f,hf,hk,hf',he⟩ := hc ⟨X,n,M,hs⟩
  letI : IrreducibleSpace U := hi
  obtain ⟨y,rfl⟩ := hf' z
  have h := V.pullback_monodromyGroup_le hf y
  have H := h.trans hΓ
  have ht := B.M.smooth_restrictOpen ho B.smooth
  have L := (V.pullback_domainLevel_iff hf hs ht hf'.denseRange y Γ).mpr hl
  exact (V.domainGeometry_iff_pullback hf hf' hs ht hΓ H hl).mpr
    ((V.pullback hf).domainGeometry_of_free_extension B.smooth hk he.coordinate hp hc H L
      (fun e hh => hfree e (h hh)))

theorem Variation.domainGeometry_of_freePullback (hv : V.FreePullback) : V.DomainGeometry hΓ := by
  obtain ⟨B,f,hf,hf',hfree⟩ := hv
  obtain ⟨y,rfl⟩ := hf' z
  have H := (V.pullback_monodromyGroup_le hf y).trans hΓ
  have L := (V.pullback_domainLevel_iff hf hs B.smooth hf'.denseRange y Γ).mpr hl
  exact (V.domainGeometry_iff_pullback hf hf' hs B.smooth hΓ H hl).mpr
    ((V.pullback hf).domainGeometry_of_free B.smooth hp hc H L (hfree y))

end
end ZilberPink.Coordinates
