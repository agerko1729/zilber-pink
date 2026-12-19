import ZilberPink.BBTSquarePeriod
import ZilberPink.BBTSquareTarget
import ZilberPink.BBTSquareRestriction
import ZilberPink.BBTSpaces

/-!
# Algebraic period factorization of two elliptic parameters
-/

namespace ZilberPink.Legendre.ModularSquare

open Coordinates Function Set Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (A B : Parameter M) (hs : M.Smooth) (ha : (system A B).data.a (whole X) = 2) (z : X)
    (hf : M.RegularInCharts Target (into ∘ values A B))

def factor : (system A B).AlgebraicPeriodFactor hs (monodromy_le_level A B z) Target := by
  let hd := fullDomain A B hs ha z
  let E := planeCoord.trans (jPlane hd).symm
  have he (t : Target.Points) : invariant (E t) = planeCoord t := (jPlane hd).apply_symm_apply _
  refine ⟨_,hf,E,E.isClosedEmbedding,?_,?_⟩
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

theorem imageModel_eq {S : Set (Vec 2)} (hh : range (values A B) = S) (hc : IsClosed S) :
    ((factor A B hs ha z hf).reducedImage : Set _) = into '' S := by
  have h := hf.imageClosure_classical (whole X)
  change Target.value ⁻¹' ((factor A B hs ha z hf).reducedImage : Set _) =
    closure (Target.point '' ((into ∘ values A B) '' univ)) at h
  rw [image_univ,range_comp,hh,image_image] at h
  change _ = closure (planeCoord.symm '' S) at h
  rw [(planeCoord.symm.isClosedMap _ hc).closure_eq] at h
  ext t
  exact Set.ext_iff.mp h (Target.point t)

theorem dominant_surjective {S : Set (Vec 2)} (hh : range (values A B) = S) (hc : IsClosed S) :
    Surjective (factor A B hs ha z hf).restrictToImage.f := by
  apply Variation.AlgebraicPeriodFactor.surjective_restrictToImage
  change range (into ∘ values A B) = _
  rw [range_comp,hh,imageModel_eq A B hs ha z hf hh hc]

end
end ZilberPink.Legendre.ModularSquare
