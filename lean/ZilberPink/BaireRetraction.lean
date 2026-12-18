import ZilberPink.AnalyticSections
import Mathlib.Topology.Baire.Lemmas

/-!
# Holomorphic retractions at points of a nonmeagre image

Compact pieces carrying holomorphic sections remain compact
after a continuous projection. Injectivity of the projection
then gives a retraction of the entire germ above an interior
point of one projected piece.
-/

namespace ZilberPink.Coordinates

open Filter Module Set Topology

theorem exists_nonmeagre_neighborhood_image {X Y : Type*} [TopologicalSpace X]
    [HereditarilyLindelofSpace X] [TopologicalSpace Y] {f : X → Y} {S : Set X}
    (hn : ¬ IsMeagre (f '' S)) : ∃ x ∈ S, ∀ U ∈ 𝓝 x, ¬ IsMeagre (f '' U) := by
  classical
  by_contra! h
  choose U hu hm using h
  obtain ⟨T, hT, ht⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover' U hu
  have he : f '' S ⊆ ⋃ x ∈ T, f '' U x.val x.property := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.mp (ht hy)
    exact mem_iUnion₂.mpr ⟨x, hx, y, hy, rfl⟩
  obtain ⟨x, _, hx⟩ := exists_of_not_isMeagre_biUnion hT (fun h => hn (h.mono he))
  exact hx (hm _ _)

theorem exists_retraction_of_nonmeagre_image
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] {S : Set E} {p : S → Y}
    (hp : Continuous p) (hi : Function.Injective p)
    {d : ℕ} {W : Set (Vec d)} (ho : IsOpen W) {F : Vec d → E}
    (ha : AnalyticOnNhd ℂ F W) (hm : MapsTo F W S)
    (hn : ¬ IsMeagre (p '' (Subtype.val ⁻¹' (F '' W)))) :
    ∃ x ∈ S, ∃ g : E → E, AnalyticAt ℂ g x ∧ ∀ᶠ y in 𝓝 x, g y ∈ S ∧ (y ∈ S → g y = y) := by
  let e := (finBasis ℂ E).equivFun.toContinuousLinearEquiv
  have he := fun x => e.toContinuousLinearMap.analyticAt x
  have hf : AnalyticOnNhd ℂ (e ∘ F) W := fun t ht => (he _).comp (ha _ ht)
  obtain ⟨C, hC, hc, hcov⟩ := analytic_sectionCover ho hf
  let q : S → Vec (finrank ℂ E) := e ∘ Subtype.val
  have hemb : IsInducing q := e.toHomeomorph.isInducing.comp IsInducing.subtypeVal
  have hh : p '' (Subtype.val ⁻¹' (F '' W)) ⊆ ⋃ c ∈ C, p '' (q ⁻¹' c.2) := by
    rintro _ ⟨x, ⟨t, ht, htx⟩, rfl⟩
    obtain ⟨c, hc, hx⟩ := mem_iUnion₂.mp (hcov (show q x ∈ (e ∘ F) '' W from ⟨t, ht, congrArg e htx⟩))
    exact mem_iUnion₂.mpr ⟨c, hc, x, hx, rfl⟩
  obtain ⟨c, hc', hn'⟩ := exists_of_not_isMeagre_biUnion hC (fun h => hn (h.mono hh))
  obtain ⟨hk, hs, hl, hr⟩ := hc c hc'
  have hsub : c.2 ⊆ range q := fun _ hy => ⟨⟨F (c.1 _), hm (hl hy)⟩, hr _ hy⟩
  have hcl : IsClosed (p '' (q ⁻¹' c.2)) := ((hemb.isCompact_preimage_iff hsub).mpr hk).image hp |>.isClosed
  have hne : (interior (p '' (q ⁻¹' c.2))).Nonempty := by
    by_contra h
    apply hn'
    apply IsNowhereDense.isMeagre
    rw [IsNowhereDense, hcl.closure_eq]
    exact not_nonempty_iff_eq_empty.mp h
  obtain ⟨_, hz⟩ := hne
  obtain ⟨x, hx, rfl⟩ := interior_subset hz
  have hv := hp.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hz)
  rw [preimage_image_eq _ hi, nhds_subtype] at hv
  obtain ⟨O, hO, hv⟩ := mem_comap.mp hv
  have hq : AnalyticAt ℂ (c.1 ∘ e) x.val := (hs _ hx).comp_of_eq (he x.val) rfl
  refine ⟨x.val, x.property, F ∘ (c.1 ∘ e), (ha _ (hl hx)).comp_of_eq hq rfl, ?_⟩
  filter_upwards [hO, hq.continuousAt.preimage_mem_nhds (ho.mem_nhds (hl hx))] with y hy hw
  exact ⟨hm hw, fun hy' => e.injective (hr _ (hv (a := ⟨y, hy'⟩) hy))⟩

end ZilberPink.Coordinates
