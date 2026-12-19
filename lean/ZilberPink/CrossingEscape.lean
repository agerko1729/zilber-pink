import ZilberPink.CrossingClosure

/-!
# Local equations at escaping points of a compactification

Fill in the entire boundary when testing closedness. For pullbacks of
analytic subsets of the period domain quotient, it is enough to test
equations at points with no period cluster value. Such points admit
neighborhoods avoiding the inverse image of any given compact set.
-/

namespace ZilberPink

open Set Filter ComplexGerms
open scoped Topology

namespace PartialLimits

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set X} {f : X → Y} (P : PartialLimits U f) {x : X}

theorem avoids (hx : x ∉ P.B) {K : Set Y} (hK : IsCompact K) :
    ∀ᶠ y in 𝓝 x, y ∈ U → f y ∉ K :=
  ((P.closed K hK).isOpen_compl.eventually_mem (fun h => hx h.1)).mono
    fun _ h hy hz => h ⟨P.subset hy,show P.g _ ∈ K from (P.agrees hy).symm ▸ hz⟩

theorem mem_iff_cluster [LocallyCompactSpace Y] (hd : Dense U) :
    x ∈ P.B ↔ ∃ y, MapClusterPt y (𝓝[U] x) f := by
  constructor
  · intro hx
    haveI := mem_closure_iff_nhdsWithin_neBot.mp (hd x)
    have h : Tendsto f (𝓝[U] x) (𝓝 (P.g x)) :=
      (P.continuous x hx).continuousWithinAt.congr' (eventually_mem_nhdsWithin.mono fun _ hy => P.agrees hy)
    exact ⟨_,h.mapClusterPt⟩
  rintro ⟨y,hy⟩
  by_contra h
  obtain ⟨K,hK,_,hk⟩ := LocallyCompactSpace.local_compact_nhds y _ univ_mem
  exact (mapClusterPt_iff_frequently.mp hy K hK) (eventually_nhdsWithin_iff.mpr (P.avoids h hk))

end PartialLimits

namespace Coordinates

namespace ProjectiveModel

variable {X : Type} [TopologicalSpace X] {U : Set X}

def fillOpen (S : Set U) : Set X := {x | ∀ h : x ∈ U, ⟨x,h⟩ ∈ S}

theorem isClosed_fillOpen (ho : IsOpen U) (S : Set U) :
    IsClosed (fillOpen S) ↔ IsClosed S := by
  classical
  constructor
  · intro h
    have he : S = Subtype.val ⁻¹' fillOpen S := by
      ext u
      exact ⟨fun h _ => h,fun h => h u.property⟩
    rw [he]
    exact h.preimage continuous_subtype_val
  intro h
  obtain ⟨A,hA,rfl⟩ := isClosed_induced_iff.mp h
  have he : fillOpen ((Subtype.val : U → X) ⁻¹' A) = A ∪ Uᶜ := by
    ext x
    exact ⟨fun h => if h' : x ∈ U then Or.inl (h h') else Or.inr h',
      fun h hx => h.elim id fun h' => (h' hx).elim⟩
  rw [he]
  exact hA.union ho.isClosed_compl

end ProjectiveModel

namespace Variation

open DomainQuotient ProjectiveModel

variable {X : Type} [TopologicalSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {U : Set X} [IrreducibleSpace U] {ho : IsOpen U}
    (V : Variation (M.restrictOpen ho) r) (hs : (M.restrictOpen ho).Smooth)
    {z : U} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)

def EscapeEquations (S : Set U) : Prop :=
  ∀ {d : ℕ} {f : Vec d → X}, M.Plot f →
    (¬ ∃ b, MapClusterPt b (𝓝[M.value ⁻¹' U] (M.point (f 0))) (V.openPeriods hs hΓ)) →
    ZerosAt (f ⁻¹' fillOpen S) 0

theorem escapeEquations_of_isClosed {S : Set U} (h : IsClosed S) : V.EscapeEquations hs hΓ S :=
  fun hf _ => (M.chartAnalyticSet_of_isClosed ((isClosed_fillOpen ho S).mpr h)).plot_analytic hf

namespace PartialPeriodExtension

variable [IrreducibleSpace X] {V hs hΓ} (E : V.PartialPeriodExtension hs hΓ)
    (hl : V.DomainLevel hs z Γ) (ht : M.Smooth) (hk : M.ClassicallyCompact)
    {A : Set (DomainQuotient Γ (V.hodgeDomain z))}

include hl ht in
theorem zerosAt_preimage (ha : AnalyticSubset A) {d : ℕ} {f : Vec d → X}
    (hf : M.Plot f) (hb : M.point (f 0) ∈ E.B) :
    ZerosAt ((E.g ∘ M.point ∘ f) ⁻¹' A) 0 := by
  let q := E.g ∘ M.point ∘ f
  have hq : ContinuousAt q 0 := (E.continuous _ hb).comp_of_eq hf.continuousAt_point rfl
  by_cases h : q 0 ∈ A
  · obtain ⟨k,⟨L⟩⟩ := V.exists_domainEmbeddingChart hs hΓ hl (q 0)
    have he := V.zerosAt_embeddingChart_image hs hΓ hl L L.mem ha h
    have hF : AnalyticAt ℂ (L.coord ∘ q) 0 := (E.germAnalytic hl ht L hb L.mem).plot hf
    apply (he.preimage hF rfl).congr
    filter_upwards [hq.tendsto.eventually (L.isOpen.mem_nhds L.mem)] with t ht
    change L.coord (q t) ∈ L.coord '' (A ∩ L.region) ↔ q t ∈ A
    exact ⟨fun ⟨y,hy,he⟩ => L.injective hy.2 ht he ▸ hy.1,fun h => ⟨_,⟨h,ht⟩,rfl⟩⟩
  · apply ZerosAt.empty.congr
    filter_upwards [hq.tendsto.eventually (ha.1.isOpen_compl.mem_nhds h)] with t ht
    exact iff_of_false (fun h => h) ht

omit [IrreducibleSpace X] in
theorem fillOpen_preimage :
    fillOpen ((V.hodgePeriodMap hΓ hs ∘ (M.restrictOpen ho).point) ⁻¹' A) =
      (E.g ∘ M.point) ⁻¹' A ∪ Uᶜ := by
  ext x
  by_cases hx : x ∈ U
  · change (∀ h : x ∈ U, V.hodgePeriodMap hΓ hs ((M.restrictOpen ho).point ⟨x,h⟩) ∈ A) ↔ E.g (M.point x) ∈ A ∨ x ∉ U
    rw [or_iff_left (not_not.mpr hx),E.agrees_on (⟨x,hx⟩ : U)]
    exact ⟨fun h => h hx,fun h _ => h⟩
  exact iff_of_true (fun h => (hx h).elim) (Or.inr hx)

include E hl ht hk in
theorem isClosed_preimage_iff_escape (ha : AnalyticSubset A) :
    let S := (V.hodgePeriodMap hΓ hs ∘ (M.restrictOpen ho).point) ⁻¹' A
    IsClosed S ↔ V.EscapeEquations hs hΓ S := by
  intro S
  refine ⟨V.escapeEquations_of_isClosed hs hΓ,fun h => (isClosed_fillOpen ho S).mp ?_⟩
  apply PlotAnalyticSet.isClosed_of_projective _ hk.projective ht.2
  intro d f hf
  letI := V.locallyCompactSpace_domain hs hΓ hl
  have hden := HorizontalExtension.dense_points M ho (nonempty_coe_sort.mp inferInstance)
  by_cases hb : M.point (f 0) ∈ E.B
  · have h₁ := E.zerosAt_preimage hl ht ha hf hb
    have h₂ : ZerosAt (f ⁻¹' Uᶜ) 0 := (M.chartAnalyticSet_of_isClosed ho.isClosed_compl).plot_analytic hf
    change ZerosAt (f ⁻¹' fillOpen S) 0
    rw [show fillOpen S = _ from E.fillOpen_preimage,preimage_union]
    exact h₁.union h₂
  exact h hf ((E.toPartialLimits.mem_iff_cluster hden).not.mp hb)

end PartialPeriodExtension
end Variation
end Coordinates
end ZilberPink
