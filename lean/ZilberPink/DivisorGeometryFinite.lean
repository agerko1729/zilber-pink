import ZilberPink.DivisorGeometryBoundary
import ZilberPink.DivisorGeometryContinuous

/-!
# Domain geometry at finite-order divisor crossings

The variation itself can have nontrivial local monodromy.
Its period map extends in the quotient. Compactness then
gives equations for the period closure and algebraicity
of the required inverse images.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter ProjectiveModel
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {U : Set X} [IrreducibleSpace U] {ho : IsOpen U}
    {V : Variation (M.restrictOpen ho) r} (h : V.FiniteBoundaryCharts) (hs : (M.restrictOpen ho).Smooth)
    {z : U} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ)

include h hl in
theorem FiniteBoundaryCharts.exists_continuousPeriodExtension : Nonempty (V.ContinuousPeriodExtension hs hΓ) := by
  classical
  letI := V.t2Space_domain hs hΓ hl
  letI := V.locallyCompactSpace_domain hs hΓ hl
  let N := M.restrictOpen ho
  let f := V.hodgePeriodMap hΓ hs ∘ N.point ∘ openValue U ∘ M.value
  let A := M.value ⁻¹' U
  have hd : Dense A := HorizontalExtension.dense_points M ho (nonempty_coe_sort.mp inferInstance)
  have he (x : M.Points) : ∃ b, Tendsto f (𝓝[A] x) (𝓝 b) ∧ (x ∈ A → b = f x) := by
    by_cases hx : M.value x ∈ U
    · have hc : ContinuousAt f x := (V.continuous_hodgePeriodMap hΓ hs).continuousAt.comp (M.continuousAt_openValue ho hx)
      exact ⟨f x,hc.continuousWithinAt,fun _ => rfl⟩
    obtain ⟨b,hb⟩ := h.exists_limit hs hΓ hl (M.value x) hx
    exact ⟨b,hb,fun h => (hx h).elim⟩
  choose g hg heq using he
  have hc : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro x S hS
    obtain ⟨D,hD,hcl,hsub⟩ := exists_mem_nhds_isClosed_subset hS
    have hh := eventually_nhdsWithin_iff.mp ((hg x).eventually hD)
    change ∀ᶠ t in 𝓝 x, g t ∈ S
    filter_upwards [hh.eventually_nhds] with t ht
    haveI := mem_closure_iff_nhdsWithin_neBot.mp (hd t)
    exact hsub (hcl.mem_of_tendsto (hg t) (eventually_nhdsWithin_iff.mpr ht))
  refine ⟨⟨⟨g,hc⟩,fun y => ?_⟩⟩
  change g (M.point y.val) = _
  rw [heq (M.point y.val) y.property]
  exact congrArg (V.hodgePeriodMap hΓ hs ∘ N.point) (openValue_eq y)

include h hl in
theorem FiniteBoundaryCharts.geometry (ht : M.Smooth) (hc : M.ClassicallyCompact) :
    V.ClosedTensorOrbits ∧ V.AnalyticPeriodClosure hΓ ∧ V.DomainGeometry hΓ := by
  have hm := V.monodromy_domainLevel hs z
  obtain ⟨P⟩ := h.exists_continuousPeriodExtension hs le_rfl hm
  have hQ : ∀ e ∈ V.monodromyGroup z, ∀ u t, pairing (V.Q z) (e.l.mulVec u) (e.l.mulVec t) = pairing (V.Q z) u t := by
    rintro _ ⟨γ,rfl⟩
    exact V.transportChange_isometry γ
  have hI : ∀ e ∈ V.monodromyGroup z, e.integral := by
    rintro _ ⟨γ,rfl⟩
    exact V.transportChange_integral γ
  have hcl := P.closedTensorOrbits hm ht hc hQ hI
  obtain ⟨E⟩ := h.exists_continuousPeriodExtension hs hΓ hl
  exact ⟨hcl,E.analyticPeriodClosure hl ht hc,V.closedTransported_of_tensorOrbits hcl,E.singular_preimage hl ht hc⟩

theorem TorsionLocalMonodromy.geometry (h : V.TorsionLocalMonodromy)
    (ht : M.Smooth) (hc : M.ClassicallyCompact) (hb : M.CoordinateBoundary U)
    {z : U} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel (M.smooth_restrictOpen ho ht) z Γ) :
    V.ClosedTensorOrbits ∧ V.AnalyticPeriodClosure hΓ ∧ V.DomainGeometry hΓ :=
  (V.finiteBoundaryCharts_of_torsion hb h).geometry (M.smooth_restrictOpen ho ht) hΓ hl ht hc

end ZilberPink.Coordinates.Variation
