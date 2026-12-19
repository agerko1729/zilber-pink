import ZilberPink.DivisorGeometryFinite
import ZilberPink.ExtensionGeometryHigher

/-!
# Finite boundary charts after regular surjection

A smooth compactification with these charts on a dominating
model suffices even when no compactification of the original
base has been specified.
-/

namespace ZilberPink.Coordinates

namespace Variation

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {Γ : Subgroup (RationalChange r)}

def HasFiniteBoundaryPullback (V : Variation M r) : Prop :=
  ∃ (B : ModelObj) (U : Set B.X) (ho : IsOpen U) (_ : IrreducibleSpace U)
    (f : U → X) (hf : (B.M.restrictOpen ho).RegularInCharts M f),
      B.M.ClassicallyCompact ∧ Function.Surjective f ∧ (V.pullback hf).FiniteBoundaryCharts

theorem FiniteBoundaryCharts.hasFiniteBoundaryPullback [IrreducibleSpace X] {U : Set X} [IrreducibleSpace U]
    {ho : IsOpen U} {V : Variation (M.restrictOpen ho) r}
    (h : V.FiniteBoundaryCharts) (hs : M.Smooth) (hc : M.ClassicallyCompact) :
    V.HasFiniteBoundaryPullback :=
  ⟨⟨X,n,M,hs⟩,U,ho,inferInstance,id,(M.restrictOpen ho).regular_id,hc,Function.surjective_id,h⟩

theorem HasFiniteBoundaryPullback.geometry [IrreducibleSpace X] {V : Variation M r}
    (h : V.HasFiniteBoundaryPullback) (hs : M.Smooth) {z : X} (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ) : V.ClosedTensorOrbits ∧ V.AnalyticPeriodClosure hΓ ∧ V.DomainGeometry hΓ := by
  obtain ⟨B,U,ho,_,f,hf,hc,hf',ht⟩ := h
  obtain ⟨w,rfl⟩ := hf' z
  have ht' := B.M.smooth_restrictOpen ho B.smooth
  have hΓ' := (V.pullback_monodromyGroup_le hf w).trans hΓ
  obtain ⟨h₁,h₂,h₃⟩ := ht.geometry ht' hΓ' ((V.pullback_domainLevel_iff hf hs ht' hf'.denseRange w Γ).mpr hl) B.smooth hc
  exact ⟨(V.closedTensorOrbits_iff_pullback hf hf' hs.2).mpr h₁,
    (V.analyticPeriodClosure_iff_pullback hs hf ht' hf'.denseRange hΓ hΓ').mpr h₂,
    (V.domainGeometry_iff_pullback hf hf' hs ht' hΓ hΓ' hl).mpr h₃⟩

end Variation

def HigherGeometryBeyondFiniteBoundary : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
    (M : ProjectiveModel X n) (hs : M.Smooth) (r : ℕ) (V : Variation M r),
    4 ≤ r → 2 ≤ V.data.p (whole X) → 2 ≤ V.data.a (whole X) →
      ¬ V.HasExtendingPullback → ¬ V.HasFiniteBoundaryPullback →
      ∀ (z : X) (Γ : Subgroup (RationalChange r)) (hΓ : V.monodromyGroup z ≤ Γ),
        V.ArithmeticLevel hs z Γ →
        (∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u) →
        (∀ e ∈ Γ, e.integral) → V.DomainGeometry hΓ

theorem higherPeriodGeometry_iff_beyond_finite_boundary :
    HigherPeriodGeometry ↔ HigherGeometryBeyondFiniteBoundary := by
  rw [higherPeriodGeometry_iff_without_extension]
  constructor
  · intro hg X _ _ n M hs r V hr hp ha he _
    exact hg X n M hs r V hr hp ha he
  intro hg X _ _ n M hs r V hr hp ha he z Γ hΓ hl hQ hI
  by_cases hb : V.HasFiniteBoundaryPullback
  · exact (hb.geometry hs hΓ hl.domain).2.2
  exact hg X n M hs r V hr hp ha he hb z Γ hΓ hl hQ hI

end ZilberPink.Coordinates
