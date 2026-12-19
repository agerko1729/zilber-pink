import ZilberPink.ExtensionGeometryCodimension
import ZilberPink.ExtensionGeometryTorsion
import ZilberPink.ABPGeometry
import ZilberPink.ABPBoundary
import ZilberPink.SPModelObj
import ZilberPink.SPRegular

/-!
# Domain geometry from local monodromy

Trivial local monodromy on any smooth compactification suffices,
also after a regular surjection. The period closure uses the
original generic domain and the original level.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
    {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
    {Γ : Subgroup (RationalChange r)}

/-- A regular surjection from a smooth model on which the
pullback extends across a smooth compactification. -/
def HasExtendingPullback (V : Variation M r) : Prop :=
  ∃ (B : ModelObj) (f : B.X → X) (hf : B.M.RegularInCharts M f),
    Function.Surjective f ∧ (V.pullback hf).HasCompactExtension

theorem HasCompactExtension.hasExtendingPullback [IrreducibleSpace X] {V : Variation M r}
    (h : V.HasCompactExtension) (hs : M.Smooth) : V.HasExtendingPullback :=
  ⟨⟨X,n,M,hs⟩,id,M.regular_id,Function.surjective_id,h⟩

theorem HasExtendingPullback.geometry [IrreducibleSpace X] {V : Variation M r}
    (h : V.HasExtendingPullback) (hs : M.Smooth) {z : X} (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ) : V.ClosedTensorOrbits ∧ V.AnalyticPeriodClosure hΓ ∧ V.DomainGeometry hΓ := by
  obtain ⟨B,f,hf,ho,he⟩ := h
  obtain ⟨h₁,h₂⟩ := V.domainGeometry_of_pullback_extension hf ho hs B.smooth he hΓ hl
  refine ⟨h₁,?_,h₂⟩
  obtain ⟨w,rfl⟩ := ho z
  have hΓ' := (V.pullback_monodromyGroup_le hf w).trans hΓ
  apply (V.analyticPeriodClosure_iff_pullback hs hf B.smooth ho.denseRange hΓ hΓ').mpr
  exact (V.pullback hf).analyticPeriodClosure_of_extension B.smooth hΓ'
    ((V.pullback_domainLevel_iff hf hs B.smooth ho.denseRange w Γ).mpr hl) he

theorem hasExtendingPullback_of_trivial [IrreducibleSpace T] {P : Set T} [IrreducibleSpace P] {hp : IsOpen P}
    (V : Variation M r) {f : P → X} (hf : (N.restrictOpen hp).RegularInCharts M f)
    (ho : Function.Surjective f) (hs : N.Smooth) (hc : N.ClassicallyCompact)
    (h : (V.pullback hf).TrivialLocalMonodromy) : V.HasExtendingPullback :=
  ⟨⟨P,m,N.restrictOpen hp,N.smooth_restrictOpen hp hs⟩,f,hf,ho,h.hasCompactExtension hs hc⟩

variable {U : Set X} {ho : IsOpen U} {V : Variation (M.restrictOpen ho) r}

theorem TorsionLocalMonodromy.hasExtendingPullback [IrreducibleSpace T] {P : Set T} [IrreducibleSpace P]
    {hp : IsOpen P} (h : V.TorsionLocalMonodromy) {f : P → U}
    (hf : (N.restrictOpen hp).RegularInCharts (M.restrictOpen ho) f)
    (hsurj : Function.Surjective f) (hs : N.Smooth) (hc : N.ClassicallyCompact)
    (F : T → X) (hF : Continuous (M.point ∘ F ∘ N.value)) (he : ∀ u : P, F u.val = (f u).val)
    (z : P) (hfree : ∀ e ∈ (V.pullback hf).monodromyGroup z, IsOfFinOrder e → e = 1) :
    V.HasExtendingPullback :=
  V.hasExtendingPullback_of_trivial hf hsurj hs hc ((h.pullback hf F hF he).trivial z hfree)

variable [IrreducibleSpace X] [IrreducibleSpace U]

theorem TrivialLocalMonodromy.geometry (h : V.TrivialLocalMonodromy) (hs : M.Smooth) (hc : M.ClassicallyCompact)
    {z : U} (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel (M.smooth_restrictOpen ho hs) z Γ) :
    V.ClosedTensorOrbits ∧ V.AnalyticPeriodClosure hΓ ∧ V.DomainGeometry hΓ :=
  ((h.hasCompactExtension hs hc).hasExtendingPullback (M.smooth_restrictOpen ho hs)).geometry _ hΓ hl

theorem geometry_of_codimension (V : Variation (M.restrictOpen ho) r) (hs : M.Smooth) (hc : M.ClassicallyCompact)
    (hd : ∀ Y : Subvariety X, (Y : Set X) ⊆ Uᶜ → sdim Y + 2 ≤ sdim (whole X))
    {z : U} (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel (M.smooth_restrictOpen ho hs) z Γ) :
    V.ClosedTensorOrbits ∧ V.AnalyticPeriodClosure hΓ ∧ V.DomainGeometry hΓ :=
  (V.trivialLocalMonodromy_of_codimension hs hd).geometry hs hc hΓ hl

end ZilberPink.Coordinates.Variation
