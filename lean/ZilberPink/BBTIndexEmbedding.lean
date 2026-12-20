import ZilberPink.BBTIndexCoordinates
import ZilberPink.BBTIndexRegular
import ZilberPink.BBTIndexFactor
import ZilberPink.BBTQuasiRange

/-!
# Global affine embedding from a finite branched projection
-/

namespace ZilberPink.Coordinates.Variation

open Set Function Filter Topology DomainQuotient RiemannCover
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)
    (ha : V.data.a (whole X) = 1) (B : LineProjection (DomainQuotient Γ (V.hodgeDomain z)))
    (hj : ∀ y, Holomorphic univ y B.j)

include hs hg hl ha hj in
private theorem admissible_coord {y : DomainQuotient Γ (V.hodgeDomain z)} {k : ℕ}
    (L : EmbeddingChart y k) (i : Fin k) : B.Admissible (fun b => L.coord b i) y := by
  refine ⟨(continuous_apply i).continuousAt.comp (L.continuous y L.mem),?_⟩
  filter_upwards [L.isOpen.eventually_mem L.mem] with b hb hgood
  obtain ⟨L',hL⟩ := V.exists_projection_disk hs hg hl ha B hj b
  exact L'.germ hgood ((hL _).mp ((L.holomorphic b hb).component i))

include hl ha hj in
theorem exists_affinePeriodEmbedding :
    ∃ d, Nonempty (V.AffinePeriodEmbedding hs hg d) := by
  letI := V.t2Space_domain hs hg hl
  choose k hk using V.exists_domainEmbeddingChart hs hg hl
  let L := fun y => Classical.choice (hk y)
  let v := fun y i b => (L y).coord b i
  obtain ⟨m,F,hF,hi,hr⟩ := B.exists_coordinates k v (fun y i => V.admissible_coord hs hg hl ha B hj (L y) i)
  have hc := B.continuous_pos hF
  have hK : IsProperMap (B.pos F) :=
    isProperMap_of_comp_of_t2 hc (continuous_apply 0 : Continuous (fun u : Vec (m+1) => u 0)) B.proper
  have he : IsClosedEmbedding (B.pos F) := .of_continuous_injective_isClosedMap hc hi hK.isClosedMap
  have ht (i : Fin (m+1)) : B.Controlled (fun u => B.pos F u i) :=
    Fin.cases B.controlled_j hF i
  refine ⟨m+1,⟨⟨B.pos F,he,B.algebraic_range F hF,?_,?_,?_⟩⟩⟩
  · exact PeriodAffine.regular_tuple fun i => V.regular_controlled hs hg hl ha B hj (ht i)
  · exact fun y i => V.holomorphic_controlled hs hg hl ha B hj (ht i) y
  intro y
  choose g hg' he' using hr y
  refine ⟨k y,L y,fun z i => g i z,AnalyticAt.pi hg',?_⟩
  exact (eventually_all.mpr he').mono fun u h => funext h

include hl ha hj in
theorem exists_factor_of_projection :
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : IrreducibleSpace T) (m : ℕ) (N : ProjectiveModel T m)
      (F : V.AlgebraicPeriodFactor hs hg N), DenseRange F.f := by
  obtain ⟨_,⟨A⟩⟩ := V.exists_affinePeriodEmbedding hs hg hl ha B hj
  exact A.exists_factor

end
end ZilberPink.Coordinates.Variation
