import ZilberPink.ABPRegular
import ZilberPink.CompactImageAlgebraicity

/-!
# Attained regular values in an analytic period-image closure

No compactness is assumed. Analyticity of the relative closure
implies density of attained regular classes in it, hence the
singular preimage cannot be the entire source.
-/

namespace ZilberPink.Coordinates

open Set Filter ComplexGerms DomainQuotient
open scoped Topology

variable {r : ℕ} {Γ : Subgroup (RationalChange r)}

namespace DomainQuotient.EmbeddingChart

variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {D : Set (polarizedFrames w a Q)} {x : DomainQuotient Γ D} {k : ℕ}

theorem mem_closure_regular (L : EmbeddingChart x k) {A : Set (DomainQuotient Γ D)}
    (hx : x ∈ A) (ha : ZerosAt (L.coord '' (A ∩ L.region)) (L.coord x)) :
    x ∈ closure {y ∈ A | ∃ l, Regular A y l} := by
  have hd := ha.mem_closure_regular ⟨x,⟨hx,L.mem⟩,rfl⟩
  apply mem_closure_iff.mpr
  intro U ho hu
  have ht := L.continuous_recover (L.coord x) (mem_image_of_mem _ L.mem)
  have hn : ∀ᶠ t in 𝓝 (L.coord x), t ∈ L.coord '' L.region → L.recover t ∈ U := by
    apply eventually_nhdsWithin_iff.mp
    apply ht
    rw [L.left_inv x L.mem]
    exact ho.mem_nhds hu
  obtain ⟨_,⟨⟨y,⟨hy,hr⟩,rfl⟩,l,hl⟩,hu⟩ := ((mem_closure_iff_frequently.mp hd).and_eventually hn).exists
  exact ⟨y, L.left_inv y hr ▸ hu (mem_image_of_mem _ hr), hy, l, (L.regular_iff hr hy l).mpr hl⟩

end DomainQuotient.EmbeddingChart

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ)

include hs hΓ hl in
theorem closure_attained_regular_of_analytic {A : Set (DomainQuotient Γ (V.hodgeDomain z))}
    (ha : AnalyticSubset (closure A)) :
    closure {y ∈ A | ∃ k, Regular (closure A) y k} = closure A := by
  refine Subset.antisymm (closure_mono fun _ h => h.1) ?_
  intro x hx
  obtain ⟨k,⟨L⟩⟩ := V.exists_domainEmbeddingChart hs hΓ hl x
  have hd := L.mem_closure_regular hx (V.zerosAt_embeddingChart_image hs hΓ hl L L.mem ha hx)
  refine closure_minimal ?_ isClosed_closure hd
  rintro y ⟨hy,l,hr⟩
  apply mem_closure_iff_frequently.mpr
  refine ((mem_closure_iff_frequently.mp hy).and_eventually
    (V.eventually_regular_domain hs hΓ hl isClosed_closure hr)).mono fun u hu => ?_
  exact ⟨hu.1,l,hu.2 (subset_closure hu.1)⟩

include hs hl in
theorem domainSingular_preimage_ne_univ_of_analytic
    (ha : AnalyticSubset (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)))) :
    V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ ≠ univ := by
  let A := V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)
  have hn : A.Nonempty := by
    unfold A
    rw [V.hodgePeriodImage_eq hΓ hs]
    exact ⟨_,M.point z,mem_univ _,rfl⟩
  have hd := V.closure_attained_regular_of_analytic hs hΓ hl ha
  have he : {y ∈ A | ∃ k, Regular (closure A) y k}.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,closure_empty] at hd
    exact hn.ne_empty (eq_empty_of_subset_empty (subset_closure.trans_eq hd.symm))
  obtain ⟨x,hx,k,hr⟩ := he
  rw [show A = V.hodgePeriodMap hΓ hs '' univ from V.hodgePeriodImage_eq hΓ hs (whole X)] at hx
  obtain ⟨u,_,rfl⟩ := hx
  intro h
  have hm : V.chosenPeriodMap hΓ (M.value u) ∈ V.hodgeSingular hΓ := h.ge (mem_univ _)
  rw [V.mem_hodgeSingular_iff hΓ hs,M.point_value] at hm
  exact hm ⟨k,hr⟩

end Variation
end ZilberPink.Coordinates
