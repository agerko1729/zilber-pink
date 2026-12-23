import ZilberPink.BBTSquareInvariant
import ZilberPink.BBTExistModular
import ZilberPink.BBTSquareFactor

/-!
# An algebraic image for an ordered pair of half-plane systems

We use the whole ordered modular quotient when the joint domain
has dimension two. The pair of j-functions can have image of
smaller dimension or a singular image. The ambient comparison
follows `BBTSquareFactor` and its restriction to the reduced image.
-/

/-!
## The ordered modular domain of two arbitrary half-plane systems

We extend the two-projection argument of `BBTSquareDomain`.
Only the dimension of the joint orbit is prescribed.
-/

namespace ZilberPink.Legendre.ModularSquare.Charts

open Coordinates Set WeightedVariation HodgeSum
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} (A B : UpperCharts M)

abbrev weighted : WeightedVariation M 1 := ⟨2,A.variation,rfl⟩

abbrev system : Variation M 4 := A.variation.directSum B.variation rfl

theorem monodromy_le_level (z : X) : (system A B).monodromyGroup z ≤ level := by
  rintro _ ⟨γ,rfl⟩
  exact ⟨A.variation.transportChange γ,A.monodromy_le_level z ⟨γ,rfl⟩,
    B.variation.transportChange γ,B.monodromy_le_level z ⟨γ,rfl⟩,
    RationalChange.eq_of_left_eq (A.variation.directSum_transport B.variation rfl γ).symm⟩

variable [IrreducibleSpace X] (hs : M.Smooth) (z : X)

include hs in
theorem displays_domain (C : (system A B).hodgeDomain z) : ∃ u, Displays C.val.val u := by
  let F := MarkedProjection.fst (weighted A) (weighted B)
  let K := MarkedProjection.snd (weighted A) (weighted B)
  obtain ⟨_,T,ht,he⟩ := C.property
  have hh : T = block (F.P.l T) (K.P.l T) :=
    eq_block_of_respects (F.maps_generic (realIdentityGroup_subset ht)).1
      (K.maps_generic (realIdentityGroup_subset ht)).1
  have hA := (A.variation.polarized z z (A.variation.covers z)).of_real_similitude_group
    (A.variation.genericGroup_le_similitudeGroup hs z) (F.maps_real ht)
  have hB := (B.variation.polarized z z (B.variation.covers z)).of_real_similitude_group
    (B.variation.genericGroup_le_similitudeGroup hs z) (K.maps_real ht)
  have hd := displays_block hA.mem_polarizedFrames hB.mem_polarizedFrames
  rw [← block_mul,← hh] at hd
  exact ⟨_,displays_of_steps he hd⟩

variable (ha : (system A B).data.a (whole X) = 2)
include hs ha

theorem flag_mem_domain (u : upper) : flag u ∈ (system A B).hodgeDomain z := by
  let V := system A B
  apply all_flags (V.hodgeDomain_flagInvariant z) (displays_domain A B hs z)
  · intro C
    have h := (system A B).exists_hodgeParameter hs C
    rw [ha] at h
    exact h
  · exact (V.rational_genericGroup hs z).isClosed_genericDomain
      (V.polarized z z (V.covers z)) (V.torus_subset_genericGroup z)
  exact ⟨_,V.transportedFrame_mem_hodgeDomain hs (.refl (M.point z))⟩

theorem mem_domain {C : Flags} {v : Vec 2} (h : Displays C.val v) :
    C ∈ (system A B).hodgeDomain z :=
  mem_of_flagInvariant ((system A B).hodgeDomain_flagInvariant z) (flag_mem_domain A B hs z ha ⟨v,h.1⟩) h.2

theorem preserves_domain : (system A B).PreservesDomain z level := by
  rintro g hg _ ⟨C,hC,rfl⟩
  let E := g.moveFrame (isometry g hg) C
  refine ⟨E,?_,rfl⟩
  obtain ⟨u,hu⟩ := displays_domain A B hs z ⟨C,hC⟩
  obtain ⟨e,he,f,hf,rfl⟩ := hg
  have h := displays_block (e.mul_mem_polarizedFrames he.2 (UpperCharts.frame_flag (hu.1 0)))
    (f.mul_mem_polarizedFrames hf.2 (UpperCharts.frame_flag (hu.1 1)))
  rw [← block_mul] at h
  exact mem_domain A B hs z ha (displays_of_steps (fun p => step_mul_congr _ (hu.2 p)) h)

theorem arithmetic_level : (system A B).ArithmeticLevel hs z level := by
  let V := system A B
  have hd := preserves_domain A B hs z ha
  have hl : V.integralDomainGroup hs z ≤ level := by
    intro g hg
    let F := MarkedProjection.fst (weighted A) (weighted B)
    let K := MarkedProjection.snd (weighted A) (weighted B)
    have hh : g ∈ V.monodromyGroup z ⊔ V.integralDomainGroup hs z
      := (show V.integralDomainGroup hs z ≤ V.monodromyGroup z ⊔ V.integralDomainGroup hs z from le_sup_right) hg
    obtain ⟨hr,e,he,hE⟩ := F.projectable_sup hs z (Γ := Modular.level) (fun _ hi hq => ⟨hi,hq⟩) hh
    obtain ⟨ht,f,hf,hF⟩ := K.projectable_sup hs z (Γ := Modular.level) (fun _ hi hq => ⟨hi,hq⟩) hh
    have heq : g.l = block (F.P.l g.l) (K.P.l g.l) := eq_block_of_respects hr ht
    rw [hE,hF] at heq
    exact ⟨e,he,f,hf,RationalChange.eq_of_left_eq heq.symm⟩
  refine ⟨hd,V.integralDomainGroup_relIndex hs z hd integral isometry,?_⟩
  rw [Subgroup.relIndex_eq_one.mpr hl]
  exact one_ne_zero

theorem fullDomain : FullDomain ((system A B).hodgeDomain z) := by
  let V := system A B
  have hl := arithmetic_level A B hs z ha
  refine ⟨displays_domain A B hs z,flag_mem_domain A B hs z ha,?_,?_⟩
  · exact V.hodgeDomain_locallySaturated isometry (V.normalizes_of_preserves_domain hs z hl.1) hs
  exact V.exists_domainEmbeddingChart hs (monodromy_le_level A B z) hl.domain

end
end ZilberPink.Legendre.ModularSquare.Charts

/-! ## The algebraic factor -/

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
