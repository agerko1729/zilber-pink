import ZilberPink.PeriodClosure
import ZilberPink.ComplexTopology
import ZilberPink.CompactCurve

/-!
# The polarized period map on classical points

Local holomorphic frames make the polarized period map
continuous on a smooth base. On compact bases the images of
closed subvarieties are compact. For integral isometries these
images are closed in the Hausdorff quotient.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set PolarizedQuotient
open scoped Topology Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
  {n r d : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
  {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)

noncomputable def polarizedPeriodMap (_ : V.monodromyGroup z ≤ Γ) (x : M.Points) :
    PolarizedQuotient V.weight V.label (V.Q z) Γ :=
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point (M.value x)) (M.point z)
  PolarizedQuotient.mk Γ ⟨(V.transportedFrame γ).val, (V.transportedFrame γ).property,
    (V.transportedFrame γ).val, V.polarized_transportedFrame γ, fun _ => rfl⟩

@[simp] theorem forget_polarizedPeriodMap (x : M.Points) :
    forget Γ (V.polarizedPeriodMap hΓ x) = V.chosenPeriodMap hΓ (M.value x) := by
  letI := M.pathConnected_points
  exact (V.chosenPeriodMap_eq_class hΓ (PathConnectedSpace.somePath (M.point (M.value x)) (M.point z))).symm

theorem polarizedPeriodImage_eq_image (Y : Subvariety X) :
    V.polarizedPeriodImage hΓ Y = V.polarizedPeriodMap hΓ '' (M.value ⁻¹' (Y : Set X)) := by
  ext y
  constructor
  · rintro ⟨x, hx, he⟩
    exact ⟨M.point x, hx, forget_injective Γ ((V.forget_polarizedPeriodMap hΓ _).trans he)⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨M.value x, hx, (V.forget_polarizedPeriodMap hΓ x).symm⟩

theorem polarizedPeriodMap_plot_lift {f : Vec d → X} (hf : M.Plot f) :
    ∃ B : Vec d → Mat r, AnalyticAt ℂ B 0 ∧ ∀ᶠ t in 𝓝 0,
      ∃ C : polarizedFrames V.weight V.label (V.Q z), C.val = B t ∧
        PolarizedQuotient.mk Γ C = V.polarizedPeriodMap hΓ (M.point (f t)) := by
  obtain ⟨B, hB, he⟩ := V.chosenPeriodMap_plot_lift hΓ hf
  refine ⟨B, hB, ?_⟩
  filter_upwards [he] with t ht
  obtain ⟨hm, he⟩ := ht
  obtain ⟨x, _, γ, hγ⟩ := hm.2
  have hb : B t ∈ polarizedFrames V.weight V.label (V.Q z) :=
    ⟨hm.1, (V.transportedFrame γ).val, V.polarized_transportedFrame γ,
      fun p => (hγ p).trans (V.step_transportedFrame γ p).symm⟩
  refine ⟨⟨B t, hb⟩, rfl, forget_injective Γ ?_⟩
  rw [V.forget_polarizedPeriodMap, M.value_point]
  exact he.symm

theorem continuous_polarizedPeriodMap (hs : M.Smooth) : Continuous (V.polarizedPeriodMap hΓ) := by
  refine continuous_iff_continuousAt.mpr fun x W hW => ?_
  apply (M.eventually_point_iff (M.value x) _).mpr
  obtain ⟨L⟩ := hs.2.exists_local_plot (M.value x)
  apply L.near_of_eventually
  obtain ⟨B, hB, he⟩ := V.polarizedPeriodMap_plot_lift hΓ L.plot
  obtain ⟨C, hC, hc⟩ := he.self_of_nhds
  rw [L.center, M.point_value] at hc
  have hm : Continuous (PolarizedQuotient.mk (w := V.weight) (a := V.label) (Q := V.Q z) Γ) :=
    isQuotientMap_quotient_mk'.continuous
  have h := hm.continuousAt.preimage_mem_nhds (hc.symm ▸ hW)
  rw [nhds_subtype, hC] at h
  obtain ⟨O, hO, ho⟩ := mem_comap.mp h
  filter_upwards [he, hB.continuousAt.tendsto.eventually hO] with t ht hv
  obtain ⟨D, hd, he⟩ := ht
  have hh : PolarizedQuotient.mk Γ D ∈ W := ho (a := D) (show D.val ∈ O from hd.symm ▸ hv)
  exact he ▸ hh

theorem isCompact_polarizedPeriodImage (hs : M.Smooth) (hk : M.ClassicallyCompact) (Y : Subvariety X) :
    IsCompact (V.polarizedPeriodImage hΓ Y) := by
  letI := M.compactSpace_points_iff.mpr hk
  rw [V.polarizedPeriodImage_eq_image]
  exact (Y.isClosed.preimage M.continuous_value).isCompact.image (V.continuous_polarizedPeriodMap hΓ hs)

theorem isClosed_polarizedPeriodImage (hs : M.Smooth) (hk : M.ClassicallyCompact)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) (Y : Subvariety X) : IsClosed (V.polarizedPeriodImage hΓ Y) := by
  letI := t2Space (w := V.weight) (a := V.label) Γ hQ hI
  exact (V.isCompact_polarizedPeriodImage hΓ hs hk Y).isClosed

end ZilberPink.Coordinates.Variation
