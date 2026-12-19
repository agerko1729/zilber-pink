import ZilberPink.AnalyticScalarImage
import ZilberPink.CompactArcs
import ZilberPink.ThinDirections
import ZilberPink.AnalyticCritical

/-!
# Projecting away one direction in an analytic image

Choose a line missing the specified tangent spaces and meeting
the image in at most countably many values. On the inverse
image of this line, local constancy at each central preimage
isolates the central value.
-/

namespace ZilberPink.Coordinates

open Set Filter Module ComplexGerms Function
open scoped Topology

variable {n k : ℕ}

private theorem meagre_of_low_dim (B : Submodule ℂ (Vec n)) (h : finrank ℂ B < n) :
    IsMeagre (B : Set (Vec n)) := by
  apply IsNowhereDense.isMeagre
  rw [IsNowhereDense, B.closed_of_finiteDimensional.closure_eq]
  apply not_nonempty_iff_eq_empty.mp
  intro hn
  rw [B.eq_top_of_nonempty_interior' hn] at h
  simp at h

/-- Holomorphic maps with a common bound on their ranks.
The source dimensions need not agree. -/
structure AnalyticImageMap (n k : ℕ) where
  d : ℕ
  f : Vec d → Vec n
  U : Set (Vec d)
  isOpen : IsOpen U
  analytic : AnalyticOnNhd ℂ f U
  rank_le : ∀ t ∈ U, finrank ℂ (fderiv ℂ f t).toLinearMap.range ≤ k

/-- A finite holomorphic cover with compact pieces covering a
whole germ. Full rank is attained densely in each source. -/
structure CompactImagePresentation (S : Set (Vec n)) (x : Vec n) (k : ℕ) where
  I : Type
  finite : Finite I
  F : I → AnalyticImageMap n k
  K : ∀ i, Set (Vec (F i).d)
  compact : ∀ i, IsCompact (K i)
  subset : ∀ i, K i ⊆ (F i).U
  maps : ∀ i, MapsTo (F i).f (F i).U S
  covers : ∀ᶠ y in 𝓝 x, y ∈ S → ∃ i, y ∈ (F i).f '' K i
  full : ∀ i t, t ∈ (F i).U → ∃ᶠ u in 𝓝 t, finrank ℂ (fderiv ℂ (F i).f u).toLinearMap.range = k

/-- A projection isolating the central value whose derivatives
are onto densely in every source. -/
structure CompactImagePresentation.Good {S : Set (Vec n)} {x : Vec n}
    (P : CompactImagePresentation S x k) (π : Vec n →L[ℂ] Vec k) : Prop where
  isolates : ∀ᶠ y in 𝓝 x, y ∈ S → π y = π x → y = x
  full : ∀ i t, t ∈ (P.F i).U → ∃ᶠ u in 𝓝 t, Surjective (fderiv ℂ (π ∘ (P.F i).f) u)

namespace AnalyticImageMap

variable (F : AnalyticImageMap n k) {m : ℕ}

def Isolates (π : Vec n →L[ℂ] Vec m) (x : Vec n) : Prop :=
  ∀ t ∈ F.U, F.f t = x → ∀ᶠ u in 𝓝 t, π (F.f u) = π x → F.f u = x

theorem isolates_of_countable (π : Vec n →L[ℂ] Vec m) (x : Vec n)
    (h : (F.f '' F.U ∩ π ⁻¹' {π x}).Countable) : F.Isolates π x := by
  intro t ht he
  let A := (π ∘ F.f) ⁻¹' {π x}
  have ha : ZerosAt A t := (ZerosAt.singleton _ _).preimage ((π.analyticAt _).comp (F.analytic t ht)) rfl
  have hh : ∀ᶠ u in 𝓝 t, u ∈ A → F.f u ∈ F.f '' F.U ∩ π ⁻¹' {π x} :=
    Eventually.mono (F.isOpen.mem_nhds ht) fun u hu hm => ⟨⟨u, hu, rfl⟩, hm⟩
  exact (ha.eventually_eq_of_countable_image (F.analytic t ht) h hh).mono fun _ h hm => (h hm).trans he

variable {ι : Type*} [Countable ι]

theorem exists_projection_step (F : ι → AnalyticImageMap (n + 1) k) (hk : k ≤ n) (x : Vec (n + 1))
    (T : Set (Submodule ℂ (Vec (n + 1)))) (ht : T.Countable) (hd : ∀ B ∈ T, finrank ℂ B ≤ k) :
    ∃ π : Vec (n + 1) →L[ℂ] Vec n, (∀ B ∈ T, InjOn π (B : Set _)) ∧ ∀ i, (F i).Isolates π x := by
  let S := ⋃ i, (F i).f '' (F i).U
  have hs : ThinImage S := ThinImage.iUnion fun i =>
    thinImage_of_rank_lt (F i).isOpen (F i).analytic fun t h => lt_of_le_of_lt ((F i).rank_le t h) (by omega)
  let E := ⋃ B ∈ insert ⊥ T, (B : Set (Vec (n + 1)))
  have he : IsMeagre E := by
    apply isMeagre_biUnion (ht.insert _)
    rintro B (rfl | hB)
    · apply meagre_of_low_dim
      simp
    · exact meagre_of_low_dim B (lt_of_le_of_lt (hd B hB) (by omega))
  obtain ⟨v, hv, hc⟩ := hs.exists_direction x he
  have hn : v ≠ 0 := fun h => hv (mem_iUnion₂.mpr ⟨⊥, mem_insert _ _, by simp [h]⟩)
  obtain ⟨e, he⟩ := Weierstrass.coordinates_of_direction hn
  let π := (ContinuousLinearMap.fst ℂ (Vec n) ℂ).comp e.symm.toContinuousLinearMap
  have hπ {y z} (h : π y = π z) : ∃ c : ℂ, y - z = c • v := by
    have h₀ : (e.symm (y - z)).1 = 0 := by change π _ = 0; rw [map_sub, h, sub_self]
    refine ⟨(e.symm (y - z)).2, ?_⟩
    rw [← he, ← h₀, Prod.eta, e.apply_symm_apply]
  refine ⟨π, ?_, ?_⟩
  · intro B hB y hy z hz heq
    obtain ⟨c, hc⟩ := hπ heq
    by_cases h : c = 0
    · exact sub_eq_zero.mp (by simpa [h] using hc)
    have hb : c • v ∈ B := hc ▸ B.sub_mem hy hz
    exact (hv (mem_iUnion₂.mpr ⟨B, mem_insert_of_mem _ hB, (B.smul_mem_iff h).mp hb⟩)).elim
  · intro i
    apply isolates_of_countable
    apply (hc.image (fun t : ℂ => x + t • v)).mono
    rintro y ⟨hy, hh⟩
    obtain ⟨c, he⟩ := hπ hh
    have he' : x + c • v = y := by rw [← he]; abel
    exact ⟨c, show x + c • v ∈ S from he'.symm ▸ mem_iUnion_of_mem i hy, he'⟩

end AnalyticImageMap
end ZilberPink.Coordinates
