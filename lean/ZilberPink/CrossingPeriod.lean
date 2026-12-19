import ZilberPink.CrossingProper
import ZilberPink.DivisorGeometryParameters
import ZilberPink.ABPBoundary

/-!
# The partial period map in a smooth compactification

The local holomorphic coordinates of the period map extend
holomorphically as soon as the map extends continuously.
The original period dimension controls their generic rank.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set DomainQuotient Module
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r k d : ℕ}
    {M : ProjectiveModel X n} {U : Set X} [IrreducibleSpace U] {ho : IsOpen U}
    (V : Variation (M.restrictOpen ho) r) (hs : (M.restrictOpen ho).Smooth)
    {z : U} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)

noncomputable def openPeriods : M.Points → DomainQuotient Γ (V.hodgeDomain z) :=
  V.hodgePeriodMap hΓ hs ∘ (M.restrictOpen ho).point ∘ ProjectiveModel.openValue U ∘ M.value

structure PartialPeriodExtension extends PartialLimits (M.value ⁻¹' U) (V.openPeriods hs hΓ)

namespace PartialPeriodExtension

variable {V hs hΓ} (E : V.PartialPeriodExtension hs hΓ)
    (hl : V.DomainLevel hs z Γ) (ht : M.Smooth)
    {b : DomainQuotient Γ (V.hodgeDomain z)} (L : EmbeddingChart b k)

omit [IrreducibleSpace X] in
theorem agrees_on (t : U) : E.g (M.point t.val) = V.hodgePeriodMap hΓ hs ((M.restrictOpen ho).point t) :=
  (E.agrees (show M.point t.val ∈ M.value ⁻¹' U from t.property)).trans
    (congrArg (V.hodgePeriodMap hΓ hs ∘ (M.restrictOpen ho).point) (ProjectiveModel.openValue_eq t))

include hl in
theorem image_closure_eq (hc : M.ClassicallyCompact) :
    closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole U)) = E.g '' E.B := by
  letI := M.compactSpace_points_iff.mpr hc
  letI := V.t2Space_domain hs hΓ hl
  letI := V.locallyCompactSpace_domain hs hΓ hl
  rw [V.domainPeriodImage_whole_eq_range hs hΓ]
  have he : range (V.hodgePeriodMap hΓ hs) = V.openPeriods hs hΓ '' (M.value ⁻¹' U) := by
    ext y
    constructor
    · rintro ⟨t,rfl⟩
      let u := (M.restrictOpen ho).value t
      exact ⟨M.point u.val,u.property,congrArg (V.hodgePeriodMap hΓ hs ∘ (M.restrictOpen ho).point)
        (ProjectiveModel.openValue_eq u)⟩
    rintro ⟨t,_,rfl⟩
    exact mem_range_self _
  rw [he]
  exact (E.toPartialLimits.image_eq_closure (HorizontalExtension.dense_points M ho (nonempty_coe_sort.mp inferInstance))).symm

omit [IrreducibleSpace X] in
theorem near_region {y : X} (hy : M.point y ∈ E.B) (hL : E.g (M.point y) ∈ L.region) :
    M.Near y (fun x => M.point x ∈ E.B ∧ E.g (M.point x) ∈ L.region) :=
  (M.eventually_point_iff y (fun t => t ∈ E.B ∧ E.g t ∈ L.region)).mp
    ((E.isOpen.eventually_mem hy).and ((E.continuous _ hy).eventually (L.isOpen.eventually_mem hL)))

omit [IrreducibleSpace X] in
theorem coords_eq :
    (L.coord ∘ E.g ∘ M.point) ∘ Subtype.val = L.coord ∘ V.hodgePeriodMap hΓ hs ∘ (M.restrictOpen ho).point :=
  funext fun y => congrArg L.coord (E.agrees_on y)

include hl ht in
theorem germAnalytic {y : X} (hy₀ : M.point y ∈ E.B) (hy : E.g (M.point y) ∈ L.region) :
    M.GermAnalytic (L.coord ∘ E.g ∘ M.point) y := by
  apply M.germAnalytic_of_open ht ho (nonempty_coe_sort.mp inferInstance)
  refine (E.near_region L hy₀ hy).mono fun x hx => ⟨(L.continuous _ hx.2).comp (E.continuous _ hx.1),fun hx' => ?_⟩
  apply ProjectiveModel.GermAnalytic.of_restrictOpen (ho := ho) (x := ⟨x,hx'⟩)
  rw [E.coords_eq L]
  exact V.germAnalytic_of_domainHolomorphic hs hΓ hl (L.holomorphic _ (E.agrees_on ⟨x,hx'⟩ ▸ hx.2))

include hl ht in
theorem local_ranks {y : X} (hy₀ : M.point y ∈ E.B) (hy : E.g (M.point y) ∈ L.region) (A : M.LocalPlot univ y d) :
    let F := L.coord ∘ E.g ∘ M.point
    (∀ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ (F ∘ A.g) t).toLinearMap.range ≤ (V.data.p (whole U)).toNat) ∧
    (∃ᶠ t in 𝓝 0, (V.data.p (whole U)).toNat ≤ finrank ℂ (fderiv ℂ (F ∘ A.g) t).toLinearMap.range) := by
  let N := M.restrictOpen ho
  let P := V.hodgePeriodMap hΓ hs
  let F := L.coord ∘ E.g ∘ M.point
  obtain ⟨R⟩ := V.exists_integralPresentation hs hΓ hl
  let W := R.lattice.variation hs
  let hΓ' := R.lattice.monodromyGroup_le hs hΓ
  have heq (u t : N.Points) : P t = P u ↔ W.hodgePeriodMap hΓ' hs t = W.hodgePeriodMap hΓ' hs u := by
    rw [← R.periodMap_eq hΓ,← R.periodMap_eq hΓ]
    exact R.identification.homeo.injective.eq_iff.symm
  have hn (u : U) (hu : P (N.point u) ∈ L.region) : N.Near u (fun t => P (N.point t) ∈ L.region) :=
    (N.eventually_point_iff u (fun t => P t ∈ L.region)).mp
      ((V.continuous_hodgePeriodMap hΓ hs).continuousAt (L.isOpen.mem_nhds hu))
  have hsep (u : U) (hu : P (N.point u) ∈ L.region) :
      N.GermAnalytic (F ∘ Subtype.val) u ∧ N.Near u (fun t => F t.val = F u.val ↔ t ∈ W.flagFiber u u) := by
    rw [show F ∘ Subtype.val = _ from E.coords_eq L]
    refine ⟨V.germAnalytic_of_domainHolomorphic hs hΓ hl (L.holomorphic _ hu),?_⟩
    refine ((hn u hu).and (W.near_polarizedPeriod_eq_iff hΓ' R.isometry R.integral hs (W.covers u))).mono fun t h => ?_
    have he : F t.val = F u.val ↔ P (N.point t) = P (N.point u) := by
      simp only [F,Function.comp_apply,E.agrees_on]
      exact ⟨L.injective h.1 hu,congrArg L.coord⟩
    exact he.trans ((heq _ _).trans (Subtype.ext_iff.trans h.2))
  apply A.ranks_on_open ho (nonempty_coe_sort.mp inferInstance) (E.germAnalytic hl ht L hy₀ hy)
  refine (E.near_region L hy₀ hy).mono fun x hx h C => ?_
  have hr := W.rank_separating_period_coordinates hs C
    ((hn ⟨x,h⟩ ((show E.g (M.point x) = P (N.point ⟨x,h⟩) from E.agrees_on ⟨x,h⟩) ▸ hx.2)).mono hsep)
  rw [show W.data = V.data from R.lattice.data_eq hs] at hr
  exact hr

end PartialPeriodExtension
end ZilberPink.Coordinates.Variation
