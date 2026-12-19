import ZilberPink.DivisorGeometryRank
import ZilberPink.ABPBoundary

/-!
# A continuous extension to the generic domain quotient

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

structure ContinuousPeriodExtension where
  map : C(M.Points,DomainQuotient Γ (V.hodgeDomain z))
  agrees : ∀ t : U, map (M.point t.val) = V.hodgePeriodMap hΓ hs ((M.restrictOpen ho).point t)

namespace ContinuousPeriodExtension

variable {V hs hΓ} (E : V.ContinuousPeriodExtension hs hΓ)
    (hl : V.DomainLevel hs z Γ) (ht : M.Smooth)
    {b : DomainQuotient Γ (V.hodgeDomain z)} (L : EmbeddingChart b k)

include hl in
theorem image_closure_eq (hc : M.ClassicallyCompact) :
    closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole U)) = range E.map := by
  letI := M.compactSpace_points_iff.mpr hc
  letI := V.t2Space_domain hs hΓ hl
  rw [V.domainPeriodImage_whole_eq_range hs hΓ]
  have he : range (V.hodgePeriodMap hΓ hs) = E.map '' (M.value ⁻¹' U) := by
    ext y
    constructor
    · rintro ⟨t,rfl⟩
      let u := (M.restrictOpen ho).value t
      exact ⟨M.point u.val,u.property,E.agrees u⟩
    rintro ⟨t,ht,rfl⟩
    exact ⟨(M.restrictOpen ho).point ⟨M.value t,ht⟩,(E.agrees _).symm⟩
  rw [he]
  refine Subset.antisymm (closure_minimal (image_subset_range ..) (isCompact_range E.map.continuous).isClosed) ?_
  have hd := HorizontalExtension.dense_points M ho (nonempty_coe_sort.mp inferInstance)
  rintro _ ⟨t,rfl⟩
  exact image_closure_subset_closure_image E.map.continuous ⟨t,hd t,rfl⟩

omit [IrreducibleSpace X] in
theorem near_region {y : X} (hy : E.map (M.point y) ∈ L.region) :
    M.Near y (fun x => E.map (M.point x) ∈ L.region) :=
  (M.eventually_point_iff y (fun t => E.map t ∈ L.region)).mp
    (E.map.continuous.continuousAt (L.isOpen.mem_nhds hy))

omit [IrreducibleSpace X] in
theorem coords_eq :
    (L.coord ∘ E.map ∘ M.point) ∘ Subtype.val = L.coord ∘ V.hodgePeriodMap hΓ hs ∘ (M.restrictOpen ho).point :=
  funext fun y => congrArg L.coord (E.agrees y)

include hl ht in
theorem germAnalytic {y : X} (hy : E.map (M.point y) ∈ L.region) :
    M.GermAnalytic (L.coord ∘ E.map ∘ M.point) y := by
  apply M.germAnalytic_of_open ht ho (nonempty_coe_sort.mp inferInstance)
  refine (E.near_region L hy).mono fun x hx => ⟨(L.continuous _ hx).comp E.map.continuous.continuousAt,fun hx' => ?_⟩
  apply ProjectiveModel.GermAnalytic.of_restrictOpen (ho := ho) (x := ⟨x,hx'⟩)
  rw [E.coords_eq L]
  exact V.germAnalytic_of_domainHolomorphic hs hΓ hl (L.holomorphic _ (E.agrees ⟨x,hx'⟩ ▸ hx))

include hl ht in
theorem local_ranks {y : X} (hy : E.map (M.point y) ∈ L.region) (A : M.LocalPlot univ y d) :
    let F := L.coord ∘ E.map ∘ M.point
    (∀ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ (F ∘ A.g) t).toLinearMap.range ≤ (V.data.p (whole U)).toNat) ∧
    (∃ᶠ t in 𝓝 0, (V.data.p (whole U)).toNat ≤ finrank ℂ (fderiv ℂ (F ∘ A.g) t).toLinearMap.range) := by
  let N := M.restrictOpen ho
  let P := V.hodgePeriodMap hΓ hs
  let F := L.coord ∘ E.map ∘ M.point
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
      simp only [F,Function.comp_apply,E.agrees]
      exact ⟨L.injective h.1 hu,congrArg L.coord⟩
    exact he.trans ((heq _ _).trans (Subtype.ext_iff.trans h.2))
  apply A.ranks_on_open ho (nonempty_coe_sort.mp inferInstance) (E.germAnalytic hl ht L hy)
  refine (E.near_region L hy).mono fun x hx h C => ?_
  have hr := W.rank_separating_period_coordinates hs C
    ((hn ⟨x,h⟩ ((show E.map (M.point x) = P (N.point ⟨x,h⟩) from E.agrees ⟨x,h⟩) ▸ hx)).mono hsep)
  rw [show W.data = V.data from R.lattice.data_eq hs] at hr
  exact hr

end ContinuousPeriodExtension
end ZilberPink.Coordinates.Variation
