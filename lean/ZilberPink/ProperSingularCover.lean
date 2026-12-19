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

def Variation.FreeCrossingPullback (V : Variation M r) : Prop :=
  ∃ (B : ModelObj) (f : B.X → X) (hf : B.M.RegularInCharts M f),
    Surjective f ∧ B.M.HasCrossingCover ∧ ∀ (x : B.X) (e : RationalChange r),
      e ∈ (V.pullback hf).monodromyGroup x → IsOfFinOrder e → e = 1

theorem Variation.FreePullback.crossing {V : Variation M r}
    (h : V.FreePullback) (hc : CrossingPresentations) : V.FreeCrossingPullback := by
  obtain ⟨B,f,hf,hs,h⟩ := h
  exact ⟨B,f,hf,hs,(hc B).crossing,h⟩

variable [IrreducibleSpace X] (V : Variation M r) (hs : M.Smooth)
    (hp : ProperSingularGeometry) (hc : CrossingPresentations)
    {z : X} (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)

include hp hs hl

theorem Variation.geometry_and_companion_of_free (hb : M.HasCrossingCover)
    (hfree : ∀ e ∈ V.monodromyGroup z, IsOfFinOrder e → e = 1) :
    V.DomainGeometry hΓ ∧ V.HasPeriodCompanion hΓ := by
  obtain ⟨B,U,ho,hi,f,hf,hk,hf',he⟩ := hb
  letI : IrreducibleSpace U := hi
  obtain ⟨y,rfl⟩ := hf' z
  have h := V.pullback_monodromyGroup_le hf y
  have H := h.trans hΓ
  have ht := B.M.smooth_restrictOpen ho B.smooth
  have L := (V.pullback_domainLevel_iff hf hs ht hf'.denseRange y Γ).mpr hl
  obtain ⟨h₁,h₂⟩ := (V.pullback hf).geometry_and_companion_of_extension B.smooth hk he hp H L
    (fun e hh => hfree e (h hh))
  exact ⟨(V.domainGeometry_iff_pullback hf hf' hs ht hΓ H hl).mpr h₁,
    V.hasPeriodCompanion_of_pullback hf hs ht hf'.denseRange hΓ H h₂⟩

theorem Variation.domainGeometry_of_free (hb : M.HasCrossingCover)
    (hfree : ∀ e ∈ V.monodromyGroup z, IsOfFinOrder e → e = 1) :
    V.DomainGeometry hΓ :=
  (V.geometry_and_companion_of_free hs hp hΓ hl hb hfree).1

theorem Variation.domainGeometry_of_freeCrossing (hv : V.FreeCrossingPullback) : V.DomainGeometry hΓ := by
  obtain ⟨B,f,hf,hf',hb,hfree⟩ := hv
  obtain ⟨y,rfl⟩ := hf' z
  have H := (V.pullback_monodromyGroup_le hf y).trans hΓ
  have L := (V.pullback_domainLevel_iff hf hs B.smooth hf'.denseRange y Γ).mpr hl
  exact (V.domainGeometry_iff_pullback hf hf' hs B.smooth hΓ H hl).mpr
    ((V.pullback hf).domainGeometry_of_free B.smooth hp H L hb (hfree y))

include hc in
theorem Variation.domainGeometry_of_freePullback (hv : V.FreePullback) : V.DomainGeometry hΓ :=
  V.domainGeometry_of_freeCrossing hs hp hΓ hl (hv.crossing hc)

end
end ZilberPink.Coordinates
