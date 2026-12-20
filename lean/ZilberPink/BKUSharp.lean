import ZilberPink.BKUThreshold
import ZilberPink.BKUPuncturedOpen

/-!
# A counterexample if the loss is allowed to equal the source dimension
-/

namespace ZilberPink.Legendre.Reciprocal

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine

open IrreducibleFactors WeightedVariation PairProjector

private theorem one_infinite : {u : Line | system.pointOrbitRank u = 1}.Infinite := by
  intro h
  obtain ⟨u,hu,_⟩ := two_simultaneous
  have hz : system.pointOrbitRank u = 0 := (left.rank_zero_pair right u).mpr hu
  have hh := dense_one u
  rw [h.isClosed.closure_eq] at hh
  change system.pointOrbitRank u = 1 at hh
  omega

/-- A principal open in one variable and at most two distinct factors.
The bound holds for the strict inequality and fails for equality. -/
theorem threshold_sharp :
    ∃ (p : PrimeChart.Pol 1) (hp : p ≠ 0), let A := AffinePrincipal.obj p hp
    ∃ (z : A.X) (K : List (WeightedVariation A.M 0)), K.Nodup ∧ K.length ≤ 2 ∧
      (∀ T ∈ K, Factor (B:=A) z T) ∧ (sum K).V.data.a (whole A.X) = 2 ∧
      Bound (B:=A) K (whole A.X) (PointExcess.drops False (sum K).V (whole A.X) 1) ∧
      ¬ Bound (B:=A) K (whole A.X) (PointExcess.drops False (sum K).V (whole A.X) 0) := by
  let A := PolynomialOpen.obj poles
  let f : A.X → Line := PolynomialOpen.toLine poles
  have hf : A.M.RegularInCharts base.M f := PolynomialOpen.regular poles
  have hs : Surjective f := PolynomialOpen.surjective poles
  let V := system.pullback hf
  let z : A.X := Classical.choice inferInstance
  have hd : sdim (whole A.X) = 1 := AffinePrincipal.dimension _ _
  have ha : V.data.a (whole A.X) = 2 := by
    rw [show V.data.a _ = _ from (system.pullback_ranks hf base.smooth _).2,hf.imageClosure_whole hs.denseRange]
    exact (ranks (f z)).2.2
  obtain ⟨K,hk,hn,ht,he⟩ := short_pull (A:=A) hf hs.denseRange z
  refine ⟨PolynomialOpen.cut poles,PolynomialOpen.cut_ne poles,z,K,hk,hn,ht,(congrFun he _).trans ha,?_,?_⟩
  · have hh : (sum K).V.data.e = V.data.e := by
      funext Y
      exact congrArg (· - sdim Y) (congrFun he Y)
    have h : (sum K).V.FiniteOptima := by
      unfold Variation.FiniteOptima
      rw [hh]
      exact finiteOptima.regular_pullback hf base.smooth
    exact of_finite (B:=A) h _
  intro h
  apply h.nonDense (fun _ hx => hx.1)
  have he' : PointExcess.Dense (A:=A) False V (whole A.X) 0 := by
    intro x _
    by_contra hx
    let D := PointExcess.drops (A:=A) False V (whole A.X) 0
    have hh : ¬ (whole A.X : Set A.X) ⊆ closure D := fun h => hx (h (mem_univ x))
    have hD : D.Finite := (A.M.finite_proper_curve hd.le isClosed_closure (subset_univ _) hh).subset subset_closure
    apply one_infinite
    refine (hD.image f).subset ?_
    intro y hy
    obtain ⟨t,rfl⟩ := hs y
    refine ⟨t,⟨mem_univ _,False.elim,?_⟩,rfl⟩
    have ht' : V.pointOrbitRank t = 1 := (system.pullback_pointOrbitRank hf t).trans hy
    rw [Variation.source_defect_sdim,ha,hd,ht']
    decide
  exact he'.orbit (congrFun he)

end
end ZilberPink.Legendre.Reciprocal
