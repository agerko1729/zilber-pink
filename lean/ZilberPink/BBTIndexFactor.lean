import ZilberPink.BBTIndexCoding

/-!
# Holomorphic germs of the reduced affine period target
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
