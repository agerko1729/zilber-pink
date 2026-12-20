import ZilberPink.BBTExistPairDomain
import ZilberPink.BBTExistModular
import ZilberPink.BBTSquareFactor

/-!
# An algebraic image for an ordered pair of half-plane systems

We use the whole ordered modular quotient when the joint domain
has dimension two. The pair of j-functions can have image of
smaller dimension or a singular image. The ambient comparison
follows `BBTSquareFactor` and its restriction to the reduced image.
-/

namespace ZilberPink.Legendre.ModularSquare.Charts

open Coordinates WeightedVariation DomainQuotient Set Function
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (A B : UpperCharts M)

def values (x : X) : Vec 2 := ![A.jValue x,B.jValue x]

variable [IrreducibleSpace X] (hs : M.Smooth) (ha : (system A B).data.a (whole X) = 2) (z : X)

include ha in
theorem period (x : X) :
    invariant ((system A B).hodgePeriodMap (monodromy_le_level A B z) hs (M.point x)) = values A B x := by
  let V := system A B
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  let C : V.hodgeDomain z := ⟨_,V.transportedFrame_mem_hodgeDomain hs γ⟩
  have h (U : UpperCharts M) (F : ((weighted A).plus (weighted B)).MarkedProjection (weighted U)) :
      Modular.projectedJ F.P label C.val.val = U.jValue x := by
    let D : U.variation.hodgeDomain z := ⟨_,U.variation.transportedFrame_mem_hodgeDomain hs γ⟩
    have hh : Modular.Displays F.P label C.val.val D.val := by
      have hh := F.project_mul (F.respects_transport γ) (F.projects x) 1
      rw [F.l_transport] at hh
      exact hh
    exact hh.projectedJ.trans (U.period_jValue hs z x)
  refine (invariant_project (fullDomain A B hs z ha) C).trans ?_
  funext i
  fin_cases i
  · exact h A (MarkedProjection.fst (weighted A) (weighted B))
  · exact h B (MarkedProjection.snd (weighted A) (weighted B))

open AffineLine Filter

private def fromProduct (u : JTarget.Product JTarget) := into ![coord u.fst,coord u.snd]

private theorem regular_fromProduct : (JTarget.segre JTarget).RegularInCharts Target fromProduct := by
  let P := JTarget.segre JTarget
  let k := @Segre.index 2 2
  have hc (y : JTarget.Product JTarget) (i j : Fin 2) :
      P.chart (k 0 0) y (k i j) = ![1,coord y.fst] i * ![1,coord y.snd] j := by
    simp [P,k,ProjectiveModel.chart,ProjectiveModel.segre_rep_index,model]
  intro x
  refine ⟨univ,k 0 0,0,![1,MvPolynomial.X (k 1 0),MvPolynomial.X (k 0 1)],fun _ => 1,
    isOpen_univ,mem_univ _,fun y _ => ⟨(JTarget.segre_nonzero_iff JTarget).mpr ⟨one_ne_zero,one_ne_zero⟩,
    AffinePrincipal.nonzero _ _,fun j => ⟨by simp,?_⟩⟩⟩
  rw [fromProduct,chart_into]
  fin_cases j <;> simp [show JTarget.segre JTarget = P from rfl,hc]

include hs in
theorem regular_values : M.RegularInCharts Target (into ∘ values A B) :=
  regular_fromProduct.comp ((A.regular_modularMap hs).segreMk (B.regular_modularMap hs))

def factor : (system A B).AlgebraicPeriodFactor hs (monodromy_le_level A B z) Target := by
  let hd := fullDomain A B hs z ha
  let E := planeCoord.trans (jPlane hd).symm
  have he (t : Target.Points) : invariant (E t) = planeCoord t := (jPlane hd).apply_symm_apply _
  refine ⟨_,regular_values A B hs,E,E.isClosedEmbedding,?_,?_⟩
  · intro x
    apply injective_invariant hd
    exact (he _).trans ((planeCoord.apply_symm_apply _).trans (period A B hs ha z x).symm)
  intro t
  refine ⟨0,2,chart hd _,(fun y : Vec 3 => Fin.tail y),(fun u : Vec 2 => Fin.cons 1 u),AffinePrincipal.nonzero _ _,?_,?_,?_⟩
  · exact AnalyticAt.pi fun k => analyticAt_pi_iff.mp analyticAt_id k.succ
  · apply AnalyticAt.pi
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · exact analyticAt_const
    exact analyticAt_pi_iff.mp analyticAt_id i
  refine Eventually.of_forall fun y => ?_
  change Fin.tail (Target.chart 0 (Target.value y)) = invariant (E y) ∧
    Fin.cons 1 (invariant (E y)) = Target.chart 0 (Target.value y)
  rw [he,target_chart,Fin.tail_cons]
  exact ⟨rfl,rfl⟩

include ha in
theorem exists_algebraic_factor :
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : IrreducibleSpace T) (m : ℕ) (N : ProjectiveModel T m)
      (F : (system A B).AlgebraicPeriodFactor hs (monodromy_le_level A B z) N), DenseRange F.f := by
  let F := factor A B hs ha z
  exact ⟨_,inferInstance,Subtype.irreducibleSpace F.reducedImage.isIrreducible,_,F.imageModel,
    F.restrictToImage,F.dense_restrictToImage⟩

end
end ZilberPink.Legendre.ModularSquare.Charts
