import ZilberPink.RelativeLineBase
import ZilberPink.SpreadCompletion
import ZilberPink.PropagationRestriction

/-!
# Comparing two prescribed pointed spreads on a third one

An equivariant regular map compatible with the specified
fibers induces a dominant map on parameters. The total
loop map then has finite index whenever the fiber loop map
is surjective.
-/

namespace ZilberPink.Coordinates.FaithfulSpread

open ProjectiveModel RelativeLine Set Function PathCover
noncomputable section

variable {A B : ModelObj} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
  {z : A.X} (D : FaithfulSpread A z) (E : FaithfulSpread B (f z))

structure Comparison where
  map : Map D.stableS E.stableS
  original : ∀ y, map.f (D.i y) = E.i (f y)

namespace Comparison

variable {D E} (H : Comparison (f := f) D E)

def totalMap : D.total →* E.total :=
  FundamentalGroup.mapOfEq H.map.regular.onPoints (congrArg E.S.M.point (H.original z))

theorem on_fiber (a : A.M.Loops z) :
    H.totalMap (D.toPointedSpread.fiberLoops a) = E.toPointedSpread.fiberLoops (hf.loops z a) := by
  obtain ⟨γ,h⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a at h
  subst a
  let w := E.S.M.point (E.i (f z))
  change H.totalMap (.fromPath (Path.Homotopic.Quotient.mk (γ.map D.regular_i.onPoints.continuous))) = _
  rw [totalMap,FundamentalGroup.mapOfEq_apply]
  exact congrArg (fun p : Path w w => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
    (Path.ext (funext fun t => congrArg E.S.M.point (H.original (A.M.value (γ t)))))

theorem intertwines (g : D.total) (a : A.M.Loops z) :
    hf.loops z (D.splitExact.conjugation g a) = E.splitExact.conjugation (H.totalMap g) (hf.loops z a) := by
  apply E.faithful
  rw [← H.on_fiber hf,D.splitExact.conjugation_val,map_mul,map_mul,map_inv,H.on_fiber hf,E.splitExact.conjugation_val]

def param : Map D.stableT E.stableT :=
  (projection E.toPointedSpread).comp (H.map.comp (marking D.toPointedSpread))

theorem param_center : H.param.f D.b = E.b := by
  change E.p (H.map.f (D.s D.b)) = E.b
  rw [← D.center,H.original,E.toPointedSpread.p_i]

theorem dense_param : DenseRange H.param.f :=
  H.param.dominant (z := D.b) (by rw [H.param_center,E.generic])

theorem finite_projection : (E.toPointedSpread.baseLoops.comp H.totalMap).range.FiniteIndex := by
  let φ : D.T.M.Loops D.b →* E.T.M.Loops E.b :=
    FundamentalGroup.mapOfEq H.param.regular.onPoints (congrArg E.T.M.point H.param_center)
  haveI : φ.range.FiniteIndex := based_finiteIndex H.param.regular.onPoints (congrArg E.T.M.point H.param_center)
    (H.param.regular.finiteIndex_of_denseRange H.dense_param (D.T.M.point D.b))
  apply Subgroup.finiteIndex_of_le (H := φ.range)
  rintro _ ⟨a,rfl⟩
  refine ⟨D.toPointedSpread.sectionLoops a,?_⟩
  obtain ⟨γ,h⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a at h
  subst a
  simp only [MonoidHom.comp_apply,PointedSpread.baseLoops,totalMap,PointedSpread.sectionLoops,φ,FundamentalGroup.mapOfEq_apply]
  rfl

theorem finite (hs : Surjective (hf.loops z)) : H.totalMap.range.FiniteIndex := by
  let p := E.toPointedSpread.baseLoops
  let K := (p.comp H.totalMap).range
  have hk : p.ker ≤ H.totalMap.range := by
    rw [← E.exact_loops]
    rintro _ ⟨u,rfl⟩
    obtain ⟨v,rfl⟩ := hs u
    exact ⟨_,H.on_fiber hf v⟩
  letI : K.FiniteIndex := H.finite_projection
  letI : (K.comap p).FiniteIndex := by
    rw [Subgroup.finiteIndex_iff,Subgroup.index_comap]
    exact (Subgroup.isFiniteRelIndex_of_finiteIndex (H := K) (K := p.range)).relIndex_ne_zero
  apply Subgroup.finiteIndex_of_le (H := K.comap p)
  rintro g ⟨a,ha⟩
  have he : p (H.totalMap a) = p g := ha
  have hh : (H.totalMap a)⁻¹ * g ∈ p.ker := by
    change p ((H.totalMap a)⁻¹ * g) = 1
    rw [map_mul,map_inv,he,inv_mul_cancel]
  simpa only [mul_inv_cancel_left] using H.totalMap.range.mul_mem (show H.totalMap a ∈ H.totalMap.range from ⟨_,rfl⟩) (hk hh)

end Comparison

include hf in
theorem common_comparison : ∃ K : FaithfulSpread A z,
    Nonempty (Comparison (f := id) K D) ∧ Nonempty (Comparison (f := f) K E) := by
  let C := D.S.product E.S
  have hc : C.M.StableOverAlgebraics := D.S.M.stableOverAlgebraics_segre E.S.M D.stableS E.stableS
  obtain ⟨K,g,he,hg,ho,ha⟩ := A.exists_equivariant_spread_map C
    (D.regular_i.segreMk (E.regular_i.comp hf)) hc z
  let a := (D.S.M.regular_fst E.S.M).comp hg
  let b := (D.S.M.regular_snd E.S.M).comp hg
  have ho' (y : A.X) : (g (K.i y)).fst = D.i y := congrArg Product.fst (congrFun ho y)
  let L : FaithfulSpread A z := ⟨K,he,K.faithful_of_map D.regular_i D.faithful a (funext ho')⟩
  have ht (σ : ArithmeticAut) (y : K.S.X) := (ha σ y).trans (D.S.M.act_segre E.S.M D.stableS E.stableS σ (g y))
  exact ⟨L,⟨⟨⟨_,a,fun σ y => congrArg Product.fst (ht σ y)⟩,ho'⟩⟩,
    ⟨⟨⟨_,b,fun σ y => congrArg Product.snd (ht σ y)⟩,fun y => congrArg Product.snd (congrFun ho y)⟩⟩⟩

end
end ZilberPink.Coordinates.FaithfulSpread
