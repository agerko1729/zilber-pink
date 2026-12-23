import ZilberPink.BBTIndexCoordinates
import ZilberPink.BBTIndexRegular
import ZilberPink.BBTIndexCoding
import ZilberPink.BBTQuasiRange

/-!
# Global affine embedding from a finite branched projection
-/

/-!
## Holomorphic germs of the reduced affine period target
-/

namespace ZilberPink.Coordinates.Variation.AffinePeriodEmbedding

open Set Function DomainQuotient Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {hs : M.Smooth} {z : X} {Γ : Subgroup (RationalChange r)}
    {hg : V.monodromyGroup z ≤ Γ} {d : ℕ} (A : V.AffinePeriodEmbedding hs hg d)

def factor : V.AlgebraicPeriodFactor hs hg A.target where
  f := A.f
  regular := A.regular
  embed := A.encode
  closed := A.closed_encode
  eq_map := A.encode_f
  germs t := by
    let b := A.encode (A.target.point t)
    obtain ⟨k,L,g,hg',he⟩ := A.recovers b
    choose h hh he' using fun i => L.factors b L.mem univ (fun u => A.coord u i) (A.analytic b i)
    have ha : AnalyticAt ℂ (fun z : Vec (d+1) => Fin.tail z) (A.target.chart 0 t) :=
      AnalyticAt.pi fun i => analyticAt_pi_iff.mp analyticAt_id i.succ
    have h₀ : Fin.tail (A.target.chart 0 t) = A.coord b := by
      rw [show A.target.chart 0 t = _ from A.chart_encode (A.target.point t),Fin.tail_cons]
    refine ⟨0,k,L,fun z => g (Fin.tail z),fun z => Fin.cons 1 (fun i => h i z),
      AffinePrincipal.nonzero _ t.val,hg'.comp_of_eq ha h₀,?_,?_⟩
    · apply AnalyticAt.pi
      exact Fin.cases analyticAt_const hh
    filter_upwards [(A.closed_encode.continuous.tendsto (A.target.point t)).eventually
      (he.and (eventually_all.mpr he'))] with u hu
    rw [A.chart_encode,Fin.tail_cons]
    exact ⟨hu.1.symm,congrArg (Fin.cons 1) (funext fun i => hu.2 i (mem_univ _))⟩

include A in
theorem exists_factor :
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : IrreducibleSpace T) (m : ℕ) (N : ProjectiveModel T m)
      (F : V.AlgebraicPeriodFactor hs hg N), DenseRange F.f :=
  ⟨_,inferInstance,Subtype.irreducibleSpace A.Y.isIrreducible,_,A.target,A.factor,A.dense⟩

end
end ZilberPink.Coordinates.Variation.AffinePeriodEmbedding

/-! ## The affine period embedding -/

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
