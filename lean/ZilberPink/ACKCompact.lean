import ZilberPink.ACIEscape
import ZilberPink.EmbeddedAnalytic
import ZilberPink.RationalEmbedding
import ZilberPink.CompactArcs

/-!
# Compact analytic subsets and punctured disks

If periods of a punctured disk meet a compact
analytic subset arbitrarily near the center, all
periods sufficiently near the center lie in it.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter DomainQuotient Energy.Hermitian ComplexGerms
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M d) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange d)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ) {A : Set (DomainQuotient Γ (V.hodgeDomain z))}

include hs hΓ hl

theorem analytic_domain_singleton (b : DomainQuotient Γ (V.hodgeDomain z)) : AnalyticSubset {b} := by
  letI := V.t2Space_domain hs hΓ hl
  refine ⟨isClosed_singleton,fun C hC _ L => (ZerosAt.singleton 0 0).congr ?_⟩
  change project C = b at hC
  filter_upwards [V.eventually_domainParameter_fiber hs hΓ hl L] with t ht
  change t = 0 ↔ L.toQuotient Γ t = b
  rw [← hC]
  exact ⟨fun h => h.symm ▸ congrArg project L.center,ht⟩

theorem eventually_mem_compact_analytic_domain (hc : IsCompact A) (ha : AnalyticSubset A)
    {f : ℂ → X} {p : ℂ} {R : ℝ} (hR : 0 < R) (hf : ∀ t ∈ finiteEnd p R, M.HolomorphicCurveAt f t)
    (hm : ∃ᶠ t in 𝓝[≠] p, V.hodgePeriodMap hΓ hs (M.point (f t)) ∈ A) :
    ∀ᶠ t in 𝓝[≠] p, V.hodgePeriodMap hΓ hs (M.point (f t)) ∈ A := by
  obtain ⟨b,hb,he⟩ := hc.exists_mapClusterPt_of_frequently hm
  have hu := V.hodgePeriod_extension_of_cluster hs hΓ hl hR hf he
  let g := Function.update (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f) p b
  have h₀ : g p = b := Function.update_self ..
  have ht : Tendsto g (𝓝 p) (𝓝 b) := h₀ ▸ hu.1.tendsto
  obtain ⟨k,⟨L⟩⟩ := V.exists_domainEmbeddingChart hs hΓ hl b
  have hL : AnalyticAt ℂ (L.coord ∘ g) p := analyticAt_pi_iff.mpr fun i =>
    hu.2 univ (.of_forall fun _ => mem_univ _) _ ((L.holomorphic b L.mem).component i)
  have hA := (V.zerosAt_embeddingChart_image hs hΓ hl L L.mem ha hb).preimage hL (congrArg L.coord h₀)
  have hz : ZerosAt (g ⁻¹' A) p := by
    apply hA.congr
    filter_upwards [ht.eventually (L.isOpen.mem_nhds L.mem)] with t ht
    constructor
    · rintro ⟨y,⟨hy,hr⟩,he⟩
      exact show g t ∈ A from L.injective hr ht he ▸ hy
    exact fun hy => ⟨g t,⟨hy,ht⟩,rfl⟩
  have hh : ∀ᶠ t in 𝓝[≠] p, g t = V.hodgePeriodMap hΓ hs (M.point (f t)) :=
    eventually_mem_nhdsWithin.mono fun _ hn => Function.update_of_ne hn ..
  obtain ⟨F,hF,he⟩ := hz
  have hev := he.filter_mono (nhdsWithin_le_nhds : 𝓝[≠] p ≤ 𝓝 p)
  have hzero : ∀ᶠ t in 𝓝 p, ∀ l ∈ F, l t = 0 := by
    apply (eventually_all_finset F).mpr
    intro l hl
    rcases (hF l hl).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact h
    obtain ⟨t,ht,hh,he,hn⟩ := (hm.and_eventually (hh.and (hev.and h))).exists
    exact (hn (he.mp (show g t ∈ A from hh.symm ▸ ht) l hl)).elim
  filter_upwards [hh,hev,hzero.filter_mono nhdsWithin_le_nhds] with t ht he hu
  rw [← ht]
  exact he.mpr hu

end ZilberPink.Coordinates.Variation
