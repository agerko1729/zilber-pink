import ZilberPink.ACUGerms
import ZilberPink.ACURegular

/-!
# Coincidences of escaping ends

The branch test uses the image germ in the actual quotient.
Equal values are harmless if their incoming nonconstant
germs agree. The two parameters can belong to the same disk.
-/

namespace ZilberPink.Coordinates.DomainQuotient

open Filter Set PeriodEnds ProjectiveModel.CurveProjection
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)} {I : Type}

def CompatibleEnds (q : I → ℂ → DomainQuotient Γ D) : Prop :=
  ∃ U ∈ 𝓝[≠] (0 : ℂ),
    (∀ i, Escapes (q i) → ∀ t ∈ halfDisk ∩ U, Varies (q i) t →
      RegularImageGerm (q i t) (map (q i) (𝓝 t)) 1) ∧
    ∀ i j, Escapes (q i) → Escapes (q j) → ∀ t ∈ halfDisk ∩ U, ∀ s ∈ halfDisk ∩ U,
      Varies (q i) t → Varies (q j) s → q i t = q j s → map (q i) (𝓝 t) = map (q j) (𝓝 s)

variable [Finite I] [T2Space (DomainQuotient Γ D)]
    {q : I → ℂ → DomainQuotient Γ D} {S : Set (DomainQuotient Γ D)}

theorem CompatibleEnds.regular_off_compact (he : CompatibleEnds q) (h : EndFamily S q)
    (hemb : ∀ b ∈ S, ∃ k, Nonempty (EmbeddingChart b k)) :
    ∃ K : Set (DomainQuotient Γ D), IsCompact K ∧ ∀ b ∈ S, b ∉ K → ∃ k, Regular S b k := by
  obtain ⟨U,hU,hr,hpair⟩ := he
  obtain ⟨K,hK,hc,ht⟩ := h.exists_compact hU
  refine ⟨K,hK,fun b hb hn => ?_⟩
  have hn' (i) (hi : ¬ Escapes (q i)) : b ∉ closure (q i '' halfDisk) := fun hm => hn (hc i hi hm)
  have htest (i) (t) (hh : t ∈ halfDisk) (he : q i t = b) : Escapes (q i) ∧ t ∈ halfDisk ∩ U := by
    refine ⟨?_,hh,ht i t hh (he.symm ▸ hn)⟩
    by_contra hi
    exact hn' i hi (subset_closure ⟨t,hh,he⟩)
  have hconst (i) (t) (he : q i t = b) (hc : ¬ Varies (q i) t) : map (q i) (𝓝 t) = pure b := by
    have hh : q i =ᶠ[𝓝 t] fun _ => b := (not_frequently.mp hc).mono fun _ h => (not_ne_iff.mp h).trans he
    rw [map_congr hh,Filter.map_const]
  by_cases hv : ∃ i, ∃ t ∈ halfDisk, q i t = b ∧ Varies (q i) t
  · obtain ⟨i,t,ht,he,hv⟩ := hv
    obtain ⟨hi,ht'⟩ := htest i t ht he
    have hg : map (q i) (𝓝 t) = 𝓝[S] b := by
      refine le_antisymm (he ▸ h.map_le_germ ht) (h.germ_le hn' ?_)
      intro j s hs he'
      obtain ⟨hj,hs'⟩ := htest j s hs he'
      by_cases hv' : Varies (q j) s
      · exact (hpair j i hj hi s hs' t ht' hv' hv (he'.trans he.symm)).le
      rw [hconst j s he' hv']
      intro A hA
      exact he ▸ (show ∀ᶠ z in 𝓝 t, q i z ∈ A from hA).self_of_nhds
    have hr := hr i hi t ht' hv
    rw [he,hg] at hr
    exact ⟨1,hr.regular hb⟩
  obtain ⟨k,⟨L⟩⟩ := hemb b hb
  refine ⟨0,L.regular_of_isolated hb (h.germ_le hn' ?_)⟩
  intro i t ht he
  exact (hconst i t he (fun hv' => hv ⟨i,t,ht,he,hv'⟩)).le

theorem CompatibleEnds.finite_singular (he : CompatibleEnds q) (h : EndFamily S q)
    (hemb : ∀ b ∈ S, ∃ k, Nonempty (EmbeddingChart b k))
    (hr : ∀ b, ∀ᶠ y in 𝓝 b, y ∈ S → y ≠ b → Regular S y 1) :
    {b ∈ S | ¬ ∃ k, Regular S b k}.Finite := by
  classical
  obtain ⟨K,hK,hreg⟩ := he.regular_off_compact h hemb
  obtain ⟨F,_,hF⟩ := hK.elim_nhds_subcover _ (fun b _ => hr b)
  apply F.finite_toSet.subset
  rintro b ⟨hb,hn⟩
  have hm : b ∈ K := by by_contra hn'; exact hn (hreg b hb hn')
  obtain ⟨x,hx,hr'⟩ := mem_iUnion₂.mp (hF hm)
  by_cases he : b = x
  · exact he.symm ▸ hx
  exact (hn ⟨1,hr' hb he⟩).elim

end ZilberPink.Coordinates.DomainQuotient
