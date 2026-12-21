import ZilberPink.BKUFillingSources
import ZilberPink.ComparisonAdjointPointwise
import ZilberPink.CorrespondenceDescent
import ZilberPink.FrozenOneOptima
import ZilberPink.FrozenPowerJoin
import ZilberPink.PairProjectorRational
import ZilberPink.PointRealizationRepresentation

/-!
# Finiteness, fixed factors and sums
-/

/-!
## Pointwise matches with sources of full period dimension

The arithmetic projector estimate is an open hypothesis. The base
being tested can be complex. Neither the comparison points nor the
added period-zero summand need be defined over the algebraic numbers.
-/

namespace ZilberPink.Coordinates.WeightedVariation

noncomputable section

variable {A B E : ModelObj} {w : ℤ} {V V' : WeightedVariation A.M w}
    {W : WeightedVariation B.M w} {T : WeightedVariation E.M w}
    {hb : B.M.StableOverAlgebraics} {he : E.M.StableOverAlgebraics}

theorem FillingSource.joint (h : FillingSource hb W) (ha : A.M.StableOverAlgebraics) (n : ℕ) :
    FillingSource (A.power_stable B ha hb n) (A.joint B W n) := by
  apply FillingSource.list
  intro U hU
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hU
  exact h.pull _ (A.slot_regular B n j) (fun σ x => A.slot_act B ha hb n σ j x)

theorem FillingSource.externalPair (h : FillingSource hb W) (k : FillingSource he T) :
    FillingSource (B.M.stableOverAlgebraics_segre E.M hb he) (W.externalPair T) := by
  have hp : (B.product E).M.StableOverAlgebraics := B.M.stableOverAlgebraics_segre E.M hb he
  exact (h.pull hp (B.M.regular_fst E.M)
    (fun σ y => congrArg ProjectiveModel.Product.fst (B.M.act_segre E.M hb he σ y))).plus
    (k.pull hp (B.M.regular_snd E.M)
      (fun σ y => congrArg ProjectiveModel.Product.snd (B.M.act_segre E.M hb he σ y)))

theorem OrbitMatch.plus {x : A.X} {y : B.X} {z : E.X} (h : V.OrbitMatch W x y)
    (k : V'.OrbitMatch T x z) : (V.plus V').OrbitMatch (W.externalPair T) x ⟨y,z⟩ := by
  let U := pullback (A.M.regular_const B.M y) W
  let R := pullback (A.M.regular_const E.M z) T
  have hj := ShortPower.join_at V V' [U] [R] (x:=x)
  have e : sum ([U] ++ [R]) = U.plus R := congrArg U.plus (sum_singleton R)
  rw [e,sum_singleton U,sum_singleton R] at hj
  exact hj h k

theorem FillingSource.finiteOptima (h : FillingSource hb W) (ha : PairProjector.ArithmeticEstimate) :
    W.V.FiniteOptima :=
  (h.arithmetic.finiteOptima_iff_arithmetic_drops hb).mpr
    ((PairProjector.arithmetic_iff_estimate.mpr ha).drops hb W.V)

variable {I : Type*} [Countable I] (D : I → ModelObj) (U : ∀ i, WeightedVariation (D i).M w)

/-- Finiteness on pairs allows an arbitrary factor of period dimension zero.
This transfer uses no arithmetic hypotheses. -/
theorem finiteOptima_fixed_of_countable_matches
    (hf : ∀ i j, ((U i).externalPair (U j)).V.FiniteOptima)
    (hm : ∀ x, ∃ i y, V.OrbitMatch (U i) x y)
    (C : WeightedVariation A.M w) (hc : C.V.data.p (whole A.X) = 0) :
    (V.plus C).V.FiniteOptima := by
  apply FrozenOne.finiteOptima V C hc
  intro z
  obtain ⟨i,y,hy⟩ := hm z
  apply (FrozenOne.pair V z).finiteOptima_of_countable_matches
    (fun j => (D i).product (D j)) (fun j => (U i).externalPair (U j)) (hf i)
  intro x
  obtain ⟨j,t,ht⟩ := hm x
  have h : (V.freeze z).OrbitMatch (U i) x y := hy
  exact ⟨j,⟨y,t⟩,h.plus ht⟩

variable (hd : ∀ i, (D i).M.StableOverAlgebraics) (hu : ∀ i, FillingSource (hd i) (U i))
    (ha : PairProjector.ArithmeticEstimate) (hm : ∀ x, ∃ i y, V.OrbitMatch (U i) x y)
include hu ha hm

/-- Both the source and the matching point may vary. No map from the complex base is required. -/
theorem finiteOptima_of_filling_matches : V.V.FiniteOptima :=
  V.finiteOptima_of_countable_matches D U (fun i => (hu i).finiteOptima ha) hm

theorem finiteOptima_fixed_of_filling_matches (C : WeightedVariation A.M w)
    (hc : C.V.data.p (whole A.X) = 0) : (V.plus C).V.FiniteOptima :=
  finiteOptima_fixed_of_countable_matches D U
    (fun i j => ((hu i).externalPair (hu j)).finiteOptima ha) hm C hc

end
end ZilberPink.Coordinates.WeightedVariation

/-!
## Arithmetic descent for sums with local comparisons
-/

namespace ZilberPink.Coordinates.WeightedVariation

open Function Set Filter
open scoped Topology
noncomputable section

variable {A B C : ModelObj} {w : ℤ} {V U : WeightedVariation A.M w} {W : WeightedVariation B.M w}
    {T : WeightedVariation C.M w}

theorem OrbitMatch.trans {x : A.X} {y : B.X} {z : C.X}
    (h : V.OrbitMatch W x y) (k : W.OrbitMatch T y z) : V.OrbitMatch T x z := by
  let P := pullback (A.M.regular_const B.M y) W
  let Q := pullback (A.M.regular_const C.M z) T
  have he : ((V.plus P).plus Q).V.pointOrbitRank x = (P.plus Q).V.pointOrbitRank x :=
    point_rank_plus_of_representation (MovingField.right V P) (.refl _) x h rfl
  have hp : ((V.plus P).plus Q).V.LocalHodgeRepresentation (V.plus Q).V :=
    representation_plus (MovingField.left V P) (.refl _)
  letI := A.M.t1
  have hv := hp.orbit_le (point x)
  have hq := (MovingField.right V Q).orbit_le (point x)
  rw [Variation.domain_point,Variation.domain_point] at hv hq
  exact le_antisymm ((hv.trans_eq he).trans_eq k) hq

theorem PlotMatch.plus (hv : V.PlotMatch W) (hu : U.PlotMatch T) :
    (V.plus U).PlotMatch (W.externalPair T) := by
  intro x d f hf hx
  obtain ⟨g,⟨i,hi,ha⟩,e⟩ := hv x d f hf hx
  obtain ⟨k,⟨j,hj,hb⟩,e'⟩ := hu x d f hf hx
  let p := fun t => (⟨g t,k t⟩ : (B.product C).X)
  refine ⟨p,?_,(e.and e').mono fun t h => h.1.plus h.2⟩
  refine ⟨Segre.index i j,(hi.and hj).mono fun _ ht => (B.M.segre_nonzero_iff C.M).mpr ht,?_⟩
  exact (Segre.analyticAt_tensor ha hb).congr (.of_forall fun t => (B.M.segre_chart C.M (p t) i j).symm)

theorem PlotMatch.of_pullback {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    (h : (W.V.pullback hf).LocalHodgeRepresentation V.V) : V.PlotMatch W := by
  intro _ d g hg _
  refine ⟨f ∘ g,hf.preservesPlots hg,.of_forall fun t => ?_⟩
  obtain ⟨φ,_,_,he,hh⟩ := h.representsAt (S:=A) (g t)
  exact V.orbitMatch_of_representation W he hh

theorem PlotMatch.points (h : V.PlotMatch W) (x : A.X) : ∃ y, V.OrbitMatch W x y := by
  obtain ⟨P⟩ := A.smooth.2.exists_local_plot x
  obtain ⟨g,_,hm⟩ := h x _ P.g P.plot P.center
  exact ⟨g 0,P.center ▸ hm.self_of_nhds⟩

/-- Comparisons may vary with the analytic plot. There need be no
map from the original base to the stable base. -/
def MatchedSource (V : WeightedVariation A.M w) : Prop :=
  ∃ (B : ModelObj) (hb : B.M.StableOverAlgebraics) (W : WeightedVariation B.M w),
    FillingSource hb W ∧ V.PlotMatch W

theorem FillingSource.matched {ha : A.M.StableOverAlgebraics} (h : FillingSource ha V) : V.MatchedSource :=
  ⟨A,ha,V,h,.of_pullback A.M.regular_id (.refl _)⟩

namespace MatchedSource

theorem plus (hv : V.MatchedSource) (hu : U.MatchedSource) : (V.plus U).MatchedSource := by
  obtain ⟨B,hb,W,hW,e⟩ := hv
  obtain ⟨C,hc,T,hT,f⟩ := hu
  exact ⟨B.product C,_,W.externalPair T,hW.externalPair hT,e.plus f⟩

theorem list (L : List (WeightedVariation A.M w))
    (h : ∀ U ∈ L, U.MatchedSource (A:=A)) : (sum L).MatchedSource (A:=A) := by
  induction L with
  | nil =>
    let q : AffinePrincipal.RationalPolynomial 0 := 1
    have hq : q ≠ 0 := one_ne_zero
    let D := AffinePrincipal.obj (AffinePrincipal.rationalMap 0 q) (AffinePrincipal.rationalMap_ne hq)
    let E := empty D.M w
    let f := A.M.regular_const D.M (Classical.arbitrary D.X)
    exact ⟨D,_,E,FillingSource.list (CMSweep.stable_open q hq) [] (by simp),
      .of_pullback f (representation_empty (E.V.pullback f) w)⟩
  | cons V L ih =>
    exact (h V (List.mem_cons_self ..)).plus (ih fun U hu => h U (List.mem_cons_of_mem _ hu))

theorem arithmetic (h : V.MatchedSource) (ha : A.M.StableOverAlgebraics) (hm : V.V.OrbitFromMonodromy) :
    V.V.ArithmeticSpecials := by
  obtain ⟨B,hb,W,hW,e⟩ := h
  exact e.arithmeticSpecials ha hb hm hW.arithmetic

/-- Finiteness only needs the open arithmetic point estimate.
The original base can be complex and the monodromy condition is absent. -/
theorem finiteOptima (h : V.MatchedSource) (hA : PairProjector.ArithmeticEstimate) : V.V.FiniteOptima := by
  obtain ⟨B,_,W,hW,e⟩ := h
  exact V.finiteOptima_of_matches W (hW.finiteOptima hA) e.points

end MatchedSource

end
end ZilberPink.Coordinates.WeightedVariation
