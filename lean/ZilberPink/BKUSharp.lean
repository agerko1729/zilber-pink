import ZilberPink.BKUBorderline
import ZilberPink.IrredFactorsComplex
import ZilberPink.PairProjectorFinite
import ZilberPink.MatchingLieDominant
import ZilberPink.AffinePrincipalModel
import ZilberPink.AffineLine

/-!
# A counterexample if the loss is allowed to equal the source dimension
-/

/-!
## A repetition-free moving list of length at most a third of the Lie dimension
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace IrreducibleFactors

open WeightedVariation
variable {B : ModelObj} {z : B.X}
local notation "W" => WeightedVariation B.M 0

theorem factor_length (L : List W) (h : ∀ T ∈ L, Factor (B:=B) z T) :
    3 * L.length ≤ (sum L).r := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons T L ih =>
    have ht := (h T (by simp)).ranks
    have hk := ih (fun U hu => h U (List.mem_cons_of_mem _ hu))
    change 3 * (L.length+1) ≤ T.r + (sum L).r
    omega

theorem decompose_nodup (U : W) (hf : U.V.FullMonodromyLie B.smooth z)
    (hr : U.V.monodromyDimension z = U.r) (hp : 0 < U.r) :
    ∃ K : List W, K.Nodup ∧ 3 * K.length ≤ U.r ∧ (∀ T ∈ K, Factor (B:=B) z T) ∧
      (sum K).V.data.a = U.V.data.a := by
  classical
  obtain ⟨L,hL,he,hv⟩ := decompose (B:=B) U hf hr hp
  let K := L.toFinset.toList
  have hk (T : W) : T ∈ K ↔ T ∈ L := by simp [K]
  have hn : K.length ≤ L.length := by
    rw [show K.length = L.toFinset.card by simp [K]]
    exact Multiset.toFinset_card_le _
  have hj := factor_length (B:=B) L hL
  refine ⟨K,L.toFinset.nodup_toList,by omega,fun _ h => hL _ ((hk _).mp h),?_⟩
  have hu : (sum L).V.LocalHodgeRepresentation (sum K).V :=
    representation_sum _ fun T h => (quotient_of_mem ((hk T).mp h)).representation
  have hw : (sum K).V.LocalHodgeRepresentation (sum L).V :=
    representation_sum _ fun T h => (quotient_of_mem ((hk T).mpr h)).representation
  funext Y
  exact (le_antisymm (hu.orbit_le Y) (hw.orbit_le Y)).trans (hv.orbit Y).symm

end IrreducibleFactors

end
end ZilberPink.Coordinates

/-!
## Two irreducible moving factors suffice on the reciprocal curve and its dominant pullbacks
-/

namespace ZilberPink.Legendre.Reciprocal

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine

open WeightedVariation IrreducibleFactors PairProjector

theorem moving_orbit {z : Line} (D : system.MonodromySplit (smooth poles) z) :
    D.moving.variation.data.a = system.data.a := by
  have ha : D.moving.variation.data.a (whole (Space poles)) = 2 := (moving_ranks D).2.2.1
  have hj : system.data.a (whole (Space poles)) = 2 := (ranks z).2.2
  have hr : system.LocalHodgeRepresentation D.moving.variation :=
    system.endSubsystem_representation (smooth poles) z D.moving
  funext Y
  have hi := hr.increment (smooth poles) (le_whole Y)
  have hh := hr.orbit_le Y
  omega

variable {A : ModelObj} {f : A.X → Line}
  (hf : A.M.RegularInCharts base.M f) (hd : DenseRange f)

include hd in
theorem short_pull (y : A.X) :
    ∃ K : List (WeightedVariation A.M 0), K.Nodup ∧ K.length ≤ 2 ∧
      (∀ T ∈ K, Factor (B:=A) y T) ∧ (sum K).V.data.a = (system.pullback hf).data.a := by
  let z := f y
  obtain ⟨D⟩ := system.exists_monodromySplit_smooth (smooth poles) z
  obtain ⟨hs,_,_,ht⟩ := moving_ranks D
  let U := D.moving.variation
  have hr : (U.pullback hf).monodromyDimension y = D.s := by
    rw [Variation.monodromyDimension,U.pullback_monodromy_lie_of_dense (B:=base) (A:=A) hf hd y]
    exact D.moving_rank_at (A:=base) z
  have hg := (U.pullback_fullMonodromyLie_iff_of_dense (B:=base) (A:=A) hf hd y).mpr ht
  obtain ⟨K,hk,hn,hT,he⟩ := decompose_nodup (B:=A) (WeightedVariation.pullback hf D.moving.weighted)
    hg hr (show 0 < D.s by omega)
  change 3 * K.length ≤ D.s at hn
  refine ⟨K,hk,by omega,hT,he.trans ?_⟩
  funext Y
  exact (U.pullback_ranks hf base.smooth Y).2.trans ((congrFun (moving_orbit D) _).trans
    (system.pullback_ranks hf base.smooth Y).2.symm)

end
end ZilberPink.Legendre.Reciprocal

/-!
## The principal open for a line with finitely many parameters removed
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffineLine.PolynomialOpen

open MvPolynomial
variable (P : Finset ℂ)

def cut : PrimeChart.Pol 1 := ∏ a ∈ P, (X 0 - C a)

theorem valid (v : Vec 1) : eval v (cut P) ≠ 0 ↔ v 0 ∉ P := by
  simp only [cut,map_prod,map_sub,eval_X,eval_C,Finset.prod_ne_zero_iff,sub_ne_zero]
  exact ⟨fun h hh => h _ hh rfl,fun h a ha he => h (he.symm ▸ ha)⟩

theorem cut_ne : cut P ≠ 0 := by
  obtain ⟨x,hx⟩ := P.finite_toSet.exists_notMem
  intro h
  exact (valid P (fun _ => x)).mpr hx (by rw [h,map_zero])

abbrev obj := AffinePrincipal.obj (cut P) (cut_ne P)

def toLine (b : (obj P).X) : Space P :=
  of ((AffinePrincipal.back _ b).val 0) ((valid P _).mp (AffinePrincipal.back _ b).property)

theorem surjective : Surjective (toLine P) := by
  intro u
  let t : AffinePrincipal.region (cut P) := ⟨fun _ => coord u,(valid P _).mpr (coord_notMem u)⟩
  refine ⟨AffinePrincipal.into _ t,coord_injective ?_⟩
  change (AffinePrincipal.back (cut P) (AffinePrincipal.into _ t)).val 0 = _
  rw [AffinePrincipal.back_into]

theorem regular : (obj P).M.RegularInCharts (model P) (toLine P) := by
  change (AffinePrincipal.model (cut P)).RegularInCharts (model P) (toLine P)
  intro x
  refine ⟨univ,0,0,![1,X 1],fun _ => 1,isOpen_univ,mem_univ _,
    fun z _ => ⟨AffinePrincipal.nonzero _ z,one_ne_zero,?_⟩⟩
  change ∀ m : Fin 2, _
  intro m
  change MvPolynomial.eval _ 1 ≠ 0 ∧ (model P).chart 0 (toLine P z) m = _
  rw [chart_zero]
  fin_cases m
  · simp
  · change eval ((AffinePrincipal.model (cut P)).chart 0 z) 1 ≠ 0 ∧
      (AffinePrincipal.model (cut P)).chart 0 z 1 = MvPolynomial.eval _ (X _) / MvPolynomial.eval _ 1
    simp

end AffineLine.PolynomialOpen

end
end ZilberPink.Coordinates

/-! ## Sharpness of the strict inequality -/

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
