import ZilberPink.EmbeddingChart
import ZilberPink.QuotientEmbedding
import ZilberPink.CompactDomainGerms

/-!
# Embedding the local domain quotient

Invariant frame coordinates give an injection near each class.
Compact neighborhoods give a continuous inverse on the image.
The same coordinates test all relative holomorphic germs there.
-/

namespace ZilberPink.Coordinates

open Set Filter DomainQuotient
open scoped Topology Matrix.Norms.Elementwise

variable {r k : ℕ}

private theorem inverse_of_compact {X : Type} [TopologicalSpace X] (x : X)
    {p : X → Vec k} {K : Set X} (hc : IsCompact K) (hp : ContinuousOn p K) (hi : InjOn p K) :
    ∃ g : Vec k → X, ContinuousOn g (p '' K) ∧ ∀ y ∈ K, g (p y) = y := by
  classical
  let g := fun t => if h : t ∈ p '' K then h.choose else x
  have hl (y : X) (hy : y ∈ K) : g (p y) = y := by
    have h : p y ∈ p '' K := ⟨y, hy, rfl⟩
    simp only [g, dif_pos h]
    exact hi h.choose_spec.1 hy h.choose_spec.2
  refine ⟨g, ?_, hl⟩
  rintro _ ⟨y, hy, rfl⟩ W hW
  rw [hl y hy] at hW
  obtain ⟨U, hsub, ho, hu⟩ := mem_nhds_iff.mp hW
  have hj : IsClosed (p '' (K \ U)) := ((hc.diff ho).image_of_continuousOn (hp.mono diff_subset)).isClosed
  have hn : p y ∉ p '' (K \ U) := by
    rintro ⟨z, ⟨hz, hz'⟩, he⟩
    exact hz' ((hi hz hy he).symm ▸ hu)
  change ∀ᶠ v in 𝓝[p '' K] (p y), g v ∈ W
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hj.isOpen_compl.mem_nhds hn)] with t ht hm
  obtain ⟨z, hz, rfl⟩ := ht
  rw [hl z hz]
  apply hsub
  by_contra! he
  exact hm ⟨z, ⟨hz, he⟩, rfl⟩

namespace DomainQuotient

variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}

theorem exists_embeddingChart [LocallyCompactSpace (DomainQuotient Γ D)]
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (hI : ∀ e ∈ Γ, e.integral) (hd : LocallySaturated Γ D) (x : DomainQuotient Γ D) :
    ∃ k, Nonempty (EmbeddingChart x k) := by
  classical
  obtain ⟨k, ⟨P⟩⟩ := PolarizedQuotient.exists_momentChart hQ hI x.val
  let f : DomainQuotient Γ D → Vec k := P.coord ∘ Subtype.val
  obtain ⟨K, hk, he, hK⟩ := LocallyCompactSpace.local_compact_nhds x _
    (continuous_subtype_val.continuousAt (P.isOpen.mem_nhds P.mem))
  have hf (y) (hy : y ∈ K) : ContinuousAt f y :=
    (P.continuous y.val (he hy)).comp continuous_subtype_val.continuousAt
  have hi : InjOn f K := fun _ hu _ hv h => Subtype.ext (P.injective (he hu) (he hv) h)
  obtain ⟨g, hg, hfg⟩ := inverse_of_compact x hK (fun y hy => (hf y hy).continuousWithinAt) hi
  refine ⟨k, ⟨f, g, interior K, isOpen_interior, mem_interior_iff_mem_nhds.mpr hk,
    fun y hy => hf y (interior_subset hy), hg.mono (image_mono interior_subset),
    fun y hy => hfg y (interior_subset hy), ?_, ?_⟩⟩
  · intro y hy
    apply (holomorphic_iff hQ hd P.coord).mpr
    obtain ⟨C, hC, F, hF, h⟩ := P.holomorphic y.val (he (interior_subset hy))
    exact ⟨C, hC, F, hF, h.mono fun _ h _ => h (mem_univ _)⟩
  · intro y hy A v hv
    let u := fun t => if h : t ∈ PolarizedQuotient.mk Γ '' D then v ⟨t, h⟩ else 0
    have heq (z : DomainQuotient Γ D) : u z.val = v z := by simp only [u, dif_pos z.property]
    have hv' : Holomorphic A y (u ∘ Subtype.val) := by
      rwa [show u ∘ Subtype.val = v from funext heq]
    obtain ⟨H, hH, hh⟩ := P.factors y.val (he (interior_subset hy)) _ u ((holomorphic_iff hQ hd u).mp hv')
    refine ⟨H, hH, ?_⟩
    filter_upwards [(continuous_subtype_val.tendsto y).eventually hh] with z hz hm
    exact (hz ⟨z, hm, rfl⟩).trans (heq z)

end DomainQuotient

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}

include hs in
theorem exists_hodgeEmbeddingChart
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) (hN : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z))
    (x : DomainQuotient Γ (V.hodgeDomain z)) : ∃ k, Nonempty (EmbeddingChart x k) := by
  letI := V.locallyCompactSpace_hodge hs hQ hN
  exact exists_embeddingChart hQ hI (V.hodgeDomain_locallySaturated hQ hN hs) x

end Variation
end ZilberPink.Coordinates
