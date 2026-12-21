import ZilberPink.BKUResidualSmallPairs
import ZilberPink.BKUImages
import ZilberPink.PeriodExcessDrops
import ZilberPink.PairProjectorDense
import ZilberPink.BKUCoupledFinite
import ZilberPink.BKUDualFinite
import ZilberPink.BKUBranchPeriod
import ZilberPink.FFPeriodZero
import ZilberPink.PointExcessSets
import ZilberPink.EALow

/-!
# Orbit losses on subvarieties dominant over punctured lines

Consider regular maps from a smooth irreducible model to finitely
many punctured lines and a variation of common weight on each line.
The maps and punctures may have arbitrary complex parameters. The
subvarieties counted here must project densely to **each** line.
No independence of the maps is required.

A finite collection of closed sets detects losses of orbit dimension
strictly greater than a threshold c. For two pullbacks c = 1 works
unconditionally. For a longer list suppose each monodromy Lie
algebra has no nonzero proper rational ideal. Count the distinct
terms whose moving adjoint has orbit dimension less than two.
If the count is at most two, c = 1 works. If it is at most one,
c = 0 works. A period-zero summand can be adjoined at no cost.
The bounds also pass to local Hodge representations.

For c ≤ 1 there are finitely many qualifying relative optima on
every complex closed input. At a domain level with proper period
map there are finitely many qualifying maximal members of the BKU
atypical family, including the singular-image clause. For c = 0
all qualifying special subvarieties form a finite set.

On any other smooth model mapping regularly to this one,
`Cuts.pair_bound` controls points whose images lie on a qualifying
subvariety of rank strictly below the input rank minus c. The new
input can meet that subvariety at isolated points. The bound is
existential. It does not control isolated losses which have no
such explanation on the target.
-/

namespace ZilberPink.Coordinates.Projected

open Set
noncomputable section

variable {B : ModelObj} {r s : ℕ} {F : Set (Subvariety B.X)} {V : Variation B.M r} {c : ℤ}

/-- The closed sets distinguish nested pairs with loss greater
than c. The restriction F concerns only the smaller member. -/
def Cuts (F : Set (Subvariety B.X)) (V : Variation B.M r) (c : ℤ) : Prop :=
  ∃ D : Set (Set B.X), D.Finite ∧ (∀ H ∈ D, IsClosed H) ∧
    ∀ Z ∈ F, ∀ Y, Z ≤ Y → V.data.a Z + c < V.data.a Y →
      ∃ H ∈ D, (Z : Set B.X) ⊆ H ∧ ¬ (Y : Set B.X) ⊆ H

namespace Cuts

theorem representation (h : Cuts F V c) {W : Variation B.M s} (hw : V.LocalHodgeRepresentation W) :
    Cuts F W c := by
  obtain ⟨D,hf,hc,h⟩ := h
  refine ⟨D,hf,hc,fun Z hz Y hy ha => h Z hz Y hy ?_⟩
  have ht := hw.increment B.smooth hy
  omega

theorem enlarge (h : Cuts F V c) {A : Set B.X} (ha : IsClosed A) :
    ∃ C : Set (Subvariety B.X), C.Finite ∧ C ⊆ inside A ∧
      ∀ Z ∈ F, Z ∈ inside A → ∃ Y ∈ C, Z ≤ Y ∧ V.data.a Y ≤ V.data.a Z + c := by
  letI := B.M.noetherian
  obtain ⟨D,hf,hc,hh⟩ := h
  let U (K : Set (Set B.X)) := A ∩ ⋂₀ K
  have hu {K : Set (Set B.X)} (hk : K ⊆ D) : IsClosed (U K) :=
    ha.inter (isClosed_sInter fun H hH => hc H (hk hH))
  let C := ⋃ K ∈ 𝒫 D, maximalMembers (inside (U K))
  refine ⟨C,hf.powerset.biUnion (fun K hK => finite_maximalMembers_inside (hu hK)),?_,?_⟩
  · intro Y hY
    obtain ⟨K,_,hk⟩ := mem_iUnion₂.mp hY
    exact hk.1.trans inter_subset_left
  intro Z hz hzA
  let K := {H ∈ D | (Z : Set B.X) ⊆ H}
  have hK : K ⊆ D := fun _ h => h.1
  have ht : Z ∈ inside (U K) := subset_inter hzA (subset_sInter (fun _ h => h.2))
  obtain ⟨Y,hy,hzy⟩ := exists_maximal_inside (hu hK) ht
  refine ⟨Y,mem_iUnion₂.mpr ⟨K,hK,hy⟩,hzy,?_⟩
  by_contra! hn
  obtain ⟨H,hH,hzH,hyH⟩ := hh Z hz Y hzy hn
  exact hyH fun x hx => (hy.1 hx).2 H ⟨hH,hzH⟩

theorem finite_special (h : Cuts F V 0) : (V.data.special ∩ F).Finite := by
  obtain ⟨C,hf,_,he⟩ := h.enlarge isClosed_univ
  refine hf.subset ?_
  rintro Z ⟨hz,hZ⟩
  obtain ⟨Y,hy,hzy,hr⟩ := he Z hZ (subset_univ _)
  rcases hzy.eq_or_lt with rfl | hlt
  · exact hy
  have ht := V.domain_lt_of_special_smooth B.smooth hz hlt
  omega

theorem finite_optima (h : Cuts F V c) (hc : c ≤ 1) {A : Set B.X} (ha : IsClosed A) :
    (optima V.data.e (inside A) ∩ F).Finite := by
  obtain ⟨C,hf,hs,he⟩ := h.enlarge ha
  refine hf.subset ?_
  rintro Z ⟨hz,hZ⟩
  obtain ⟨Y,hy,hzy,hr⟩ := he Z hZ hz.1
  rcases hzy.eq_or_lt with rfl | hlt
  · exact hy
  have hd := sdim_strictMono B.smooth.1 hlt
  have ht := hz.2 Y (hs hy) hlt
  simp only [Variation.source_defect_sdim] at ht
  omega

theorem uniform_cert (h : Cuts F V c) :
    ∃ N : ℕ, ∀ Z ∈ F, ∀ x ∈ (Z : Set B.X), GradingProjector.Cert (M:=B) V x N (V.data.a Z + c) := by
  obtain ⟨C,hf,_,he⟩ := h.enlarge isClosed_univ
  choose n hn using GradingProjector.uniform_cert (B:=B) V
  obtain ⟨N,hN⟩ := (hf.image n).bddAbove
  refine ⟨N,fun Z hz x hx => ?_⟩
  obtain ⟨Y,hy,hzy,hr⟩ := he Z hz (subset_univ _)
  exact (hn Y x (hzy hx)).mono (hN ⟨Y,hy,rfl⟩) hr

/-- A cutoff of one suffices also for maximal atypical members,
including those in the singularity clause. -/
theorem finite_maximal_atypical (h : Cuts F V c) (hc : c ≤ 1) {z : B.X}
    {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel B.smooth z Γ) (hp : IsProperMap (V.hodgePeriodMap hg B.smooth)) :
    (maximalMembers (BKU.atypical V hg) ∩ F).Finite := by
  let A := V.chosenPeriodMap hg ⁻¹' V.hodgeSingular hg
  have hf := h.finite_optima hc (V.domainGeometry B.smooth hg hl).2.1
  have he : BKU.atypical V hg = V.data.atypical (inside A) := by
    rw [BKU.atypical_eq V hg B.smooth hl hp,V.atypicalBySheaf_eq B.smooth hg hl,
      V.atypicalByDimension_eq B.smooth hg hl,Variation.chosenCombined,
      V.chosenImageNumerical_eq,V.imageNumerical_eq_smooth B.smooth,V.pathSpecial_eq_smooth B.smooth]
    ext Z
    simp only [mem_union,mem_setOf_eq,Data.atypical,mem_inter_iff,image_subset_iff,inside,A]
  have hs := Data.atypical_maximal_optimal (V.data_bounds B.smooth) (inside A)
  refine ((h.finite_optima hc isClosed_univ).union hf).subset ?_
  rw [he]
  rintro Z ⟨hz,hF⟩
  rcases hs hz with hu | ha
  · exact Or.inl ⟨⟨subset_univ _,fun Y _ => hu.2 Y (mem_univ _)⟩,hF⟩
  exact Or.inr ⟨ha,hF⟩

open WeightedVariation
variable {w : ℤ}

/-- Points on a detected stratum can be tested on a different model.
The stratum need not lie inside the image of the new input. -/
theorem pair_bound (h : Cuts F V c) {A : ModelObj} {f : A.X → B.X}
    (hf : A.M.RegularInCharts B.M f) (K : List (WeightedVariation A.M w))
    (hr : (V.pullback hf).LocalHodgeRepresentation (sum K).V) (Y : Subvariety A.X) :
    PairProjector.Bound (B:=A) K Y
      {x ∈ (Y : Set A.X) | ∃ Z ∈ F, f x ∈ (Z : Set B.X) ∧ V.data.a Z + c < (sum K).V.data.a Y} := by
  letI := A.M.noetherian
  obtain ⟨C,hC,_,he⟩ := h.enlarge isClosed_univ
  let D := {Z ∈ C | V.data.a Z < (sum K).V.data.a Y}
  let T (Z : Subvariety B.X) := (Y : Set A.X) ∩ f ⁻¹' (Z : Set B.X)
  have hc (Z : Subvariety B.X) : IsClosed (T Z) := Y.isClosed.inter (Z.isClosed.preimage hf.continuous)
  let R := ⋃ Z ∈ D, maximalMembers (inside (T Z))
  have hR : R.Finite := (hC.subset (show D ⊆ C from fun _ h => h.1)).biUnion
    fun Z _ => finite_maximalMembers_inside (hc Z)
  have hb (U : R) : PairProjector.Bound (B:=A) K Y (U.val : Set A.X) := by
    obtain ⟨Z,hZ,hU,_⟩ := mem_iUnion₂.mp U.property
    have hy : U.val ≤ Y := hU.trans inter_subset_left
    have hz : hf.imageClosure U.val ≤ Z :=
      closure_minimal (image_subset_iff.mpr (hU.trans inter_subset_right)) Z.isClosed
    have ht := hr.orbit_le U.val
    rw [(V.pullback_ranks hf B.smooth _).2] at ht
    exact PairProjector.of_orbit_drop hy ((ht.trans (V.domain_mono hz)).trans_lt hZ.2)
  letI := hR.to_subtype
  choose n hn using hb
  obtain ⟨N,hN⟩ := (finite_range n).bddAbove
  refine ⟨N,?_⟩
  rintro x ⟨hx,Z,hZ,hxz,hl⟩
  obtain ⟨J,hJ,hzj,ha⟩ := he Z hZ (subset_univ _)
  have hj : ZilberPink.point x ∈ inside (T J) := singleton_subset_iff.mpr ⟨hx,hzj hxz⟩
  obtain ⟨U,hU,hxu⟩ := exists_maximal_inside (hc J) hj
  let u : R := ⟨U,mem_iUnion₂.mpr ⟨J,⟨hJ,ha.trans_lt hl⟩,hU⟩⟩
  exact (hn u x (hxu rfl)).mono (hN (mem_range_self u))

/-- Even for a point isolated on the input, a sufficiently low-rank
stratum on the target yields a bounded pair certificate. Outside a
proper closed set every stratum through the image of a strict point
must have the rank excess displayed below. -/
theorem strict_points (h : Cuts F V c) {A : ModelObj} {f : A.X → B.X}
    (hf : A.M.RegularInCharts B.M f) (K : List (WeightedVariation A.M w))
    (hr : (V.pullback hf).LocalHodgeRepresentation (sum K).V) (Y : Subvariety A.X) :
    ∃ D : Set A.X, IsClosed D ∧ ¬ (Y : Set A.X) ⊆ D ∧ ∃ N : ℕ,
      ∀ x ∈ PointExcess.drops False (sum K).V Y 1,
        (x ∈ D ∧ PairProjector.Witness (B:=A) K Y x N) ∨
        ∀ Z ∈ F, f x ∈ (Z : Set B.X) → sdim Y + 1 - c ≤ V.data.a Z - (sum K).V.pointOrbitRank x := by
  let T := {x ∈ (Y : Set A.X) | ∃ Z ∈ F, f x ∈ (Z : Set B.X) ∧ V.data.a Z + c < (sum K).V.data.a Y}
  have hb : PairProjector.Bound (B:=A) K Y T := h.pair_bound hf K hr Y
  refine ⟨closure T,isClosed_closure,hb.nonDense (fun _ hx => hx.1),hb.choose,?_⟩
  intro x hx
  by_cases ht : x ∈ T
  · exact Or.inl ⟨subset_closure ht,hb.choose_spec x ht⟩
  right
  intro Z hZ hz
  have hl : ¬ V.data.a Z + c < (sum K).V.data.a Y := fun hl => ht ⟨hx.1,Z,hZ,hz,hl⟩
  have he := hx.2.2
  rw [Variation.source_defect_sdim] at he
  omega

theorem plus {U : WeightedVariation B.M w} (h : Cuts F U.V c) (T : WeightedVariation B.M w) :
    Cuts F (U.plus T).V (c + T.V.data.a (whole B.X)) := by
  obtain ⟨D,hf,hc,hD⟩ := h
  refine ⟨D,hf,hc,fun Z hz Y hy ha => hD Z hz Y hy ?_⟩
  have ht := T.V.domain_mono (le_whole Y)
  have hj : (U.plus T).V.data.a Y ≤ U.V.data.a Y + T.V.data.a Y :=
    U.V.directSum_domain_le T.V (U.weight.trans T.weight.symm) Y
  have hl := (MovingField.left U T).orbit_le Z
  omega

/-- Keep the cutoff for a sublist if every pair involving an
additional summand detects all strict orbit drops. -/
theorem extend (L K : List (WeightedVariation B.M w)) (hk : K ⊆ L)
    (h : Cuts F (sum K).V c)
    (he : ∀ U ∈ L, U ∉ K → ∀ T ∈ L, Cuts F (U.plus T).V 0) :
    Cuts F (sum L).V c := by
  classical
  let I := ↥(L.toFinset \ K.toFinset)
  let J := ↥L.toFinset
  have hp (i : I × J) : Cuts F (i.1.val.plus i.2.val).V 0 := by
    obtain ⟨hu,hv⟩ := Finset.mem_sdiff.mp i.1.property
    exact he _ (List.mem_toFinset.mp hu) (fun hh => hv (List.mem_toFinset.mpr hh)) _
      (List.mem_toFinset.mp i.2.property)
  choose D hd hdc hs using hp
  obtain ⟨C,hc,hcc,hb⟩ := h
  refine ⟨C ∪ ⋃ i,D i,hc.union (finite_iUnion hd),?_,?_⟩
  · rintro H (hh | hh)
    · exact hcc H hh
    obtain ⟨i,hi⟩ := mem_iUnion.mp hh
    exact hdc i H hi
  intro Z hZ Y hY hr
  by_cases ha : (sum K).V.data.a Z + c < (sum K).V.data.a Y
  · obtain ⟨H,hH,ht⟩ := hb Z hZ Y hY ha
    exact ⟨H,Or.inl hH,ht⟩
  have hlt : PairLoss.loss (sum K) Z Y < PairLoss.loss (sum L) Z Y := by unfold PairLoss.loss; omega
  obtain ⟨U,hU,hk',T,hT,hh⟩ := PairLoss.exists_pair_of_relative_loss L K hk hY hlt
  have hl := hh.trans_le (PairLoss.directed_le_pair U T hY)
  let i : I × J := (⟨U,by simpa using And.intro hU hk'⟩,⟨T,List.mem_toFinset.mpr hT⟩)
  have ht : (U.plus T).V.data.a Z + 0 < (U.plus T).V.data.a Y := by unfold PairLoss.loss at hl; omega
  obtain ⟨H,hH,hf⟩ := hs i Z hZ Y hY ht
  exact ⟨H,Or.inr (mem_iUnion.mpr ⟨i,hH⟩),hf⟩

end Cuts

end

/-! ## Punctured-line pullbacks -/

open Set WeightedVariation AffineLine
noncomputable section

structure Term (B : ModelObj) (w : ℤ) where
  poles : Finset ℂ
  system : WeightedVariation (model poles) w
  map : B.X → Space poles
  regular : B.M.RegularInCharts (model poles) map

namespace Term
variable {B : ModelObj} {w : ℤ} (T U : Term B w)

def pull : WeightedVariation B.M w := pullback T.regular T.system

def Dominates (Z : Subvariety B.X) : Prop :=
  T.regular.imageClosure Z = whole (Space T.poles)

theorem dominates_of_varies {Z : Subvariety B.X} {x y : B.X} (hx : x ∈ (Z : Set B.X))
    (hy : y ∈ (Z : Set B.X)) (hne : T.map x ≠ T.map y) : T.Dominates Z := by
  let C := T.regular.imageClosure Z
  have hk : T.map x ∈ (C : Set (Space T.poles)) := subset_closure ⟨x,hx,rfl⟩
  have hl : T.map y ∈ (C : Set (Space T.poles)) := subset_closure ⟨y,hy,rfl⟩
  have hp : ZilberPink.point (T.map x) < C := lt_of_le_of_ne (singleton_subset_iff.mpr hk)
    (fun h => by rw [←h] at hl; exact hne (show T.map y = T.map x from hl).symm)
  change C = whole _
  by_contra hn
  have h := sdim_strictMono (smooth T.poles).1
  have h₁ := h hp
  have h₂ := h (lt_of_le_of_ne (le_whole C) hn)
  have h₀ : 0 ≤ sdim (ZilberPink.point (T.map x)) := Int.natCast_nonneg _
  rw [sdim_whole] at h₂
  omega

def Simple : Prop :=
  ∀ x, NoProperRationalIdeal (lieSpace (T.system.V.rational_algebraicMonodromy x))

def Large : Prop :=
  ∃ (x : Space T.poles) (D : T.system.V.MonodromySplit (smooth T.poles) x),
    2 ≤ D.moving.variation.data.a (whole (Space T.poles))

theorem simple_of_mark {x : Space T.poles}
    (h : NoProperRationalIdeal (lieSpace (T.system.V.rational_algebraicMonodromy x))) : T.Simple :=
  T.system.V.noProperRationalIdeal_at (B:=ClosedFamily.plane T.poles) h

theorem large_of_full {x : Space T.poles} (h : T.system.V.FullMonodromyLie (smooth T.poles) x)
    (ha : 2 ≤ T.system.V.data.a (whole (Space T.poles))) : T.Large := by
  obtain ⟨D⟩ := T.system.V.exists_monodromySplit_smooth (smooth T.poles) x
  exact ⟨x,D,by rwa [h.moving_orbit D]⟩

def pairMap (x : B.X) : DualLie.Plane U.poles T.poles := ⟨U.map x,T.map x⟩

theorem pair_regular : B.M.RegularInCharts ((model U.poles).segre (model T.poles)) (T.pairMap U) :=
  U.regular.segreMk T.regular

def pairSystem :=
  U.system.V.productSum T.system.V (T.system.weight.trans U.system.weight.symm)

theorem pair_rank (Z : Subvariety B.X) :
    (T.pull.plus U.pull).V.data.a Z = (T.pairSystem U).data.a ((T.pair_regular U).imageClosure Z) :=
  ((T.pairSystem U).pullback_ranks (T.pair_regular U) ((model U.poles).smooth_segre (model T.poles) (smooth U.poles) (smooth T.poles)) Z).2

theorem pair_dominates {Z : Subvariety B.X} (hT : T.Dominates Z) (hU : U.Dominates Z) :
    let Y := (T.pair_regular U).imageClosure Z
    ((model U.poles).regular_fst (model T.poles)).imageClosure Y = whole (Space U.poles) ∧
    ((model U.poles).regular_snd (model T.poles)).imageClosure Y = whole (Space T.poles) := by
  constructor
  · refine le_antisymm (le_whole _) ?_
    rw [← show U.regular.imageClosure Z = _ from hU]
    apply closure_mono
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨T.pairMap U x,subset_closure ⟨x,hx,rfl⟩,rfl⟩
  refine le_antisymm (le_whole _) ?_
  rw [← show T.regular.imageClosure Z = _ from hT]
  apply closure_mono
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨T.pairMap U x,subset_closure ⟨x,hx,rfl⟩,rfl⟩


variable {F : Set (Subvariety B.X)} (hT : ∀ Z ∈ F, T.Dominates Z) (hU : ∀ Z ∈ F, U.Dominates Z)

include hT hU in
private theorem lift_cuts {c : ℤ} (hc : 0 ≤ c)
    (hs : {K : Subvariety (DualLie.Plane U.poles T.poles) |
      ((model U.poles).regular_fst (model T.poles)).imageClosure K = whole _ ∧
      ((model U.poles).regular_snd (model T.poles)).imageClosure K = whole _ ∧
      (T.pairSystem U).data.a K + c < (T.pairSystem U).data.a (whole _)}.Finite) :
    Cuts F (T.pull.plus U.pull).V c := by
  let q := T.pair_regular U
  let e := fun K : Subvariety (DualLie.Plane U.poles T.poles) =>
    T.pairMap U ⁻¹' (K : Set (DualLie.Plane U.poles T.poles))
  refine ⟨_,hs.image e,?_,?_⟩
  · rintro _ ⟨K,_,rfl⟩
    exact K.isClosed.preimage q.continuous
  intro Z hz Y _ hl
  rw [T.pair_rank U Z,T.pair_rank U Y] at hl
  obtain ⟨hd,hd'⟩ := T.pair_dominates U (hT Z hz) (hU Z hz)
  let K := q.imageClosure Z
  have hu := (T.pairSystem U).domain_mono (le_whole (q.imageClosure Y))
  refine ⟨e K,⟨K,⟨hd,hd',hl.trans_le hu⟩,rfl⟩,fun x hx => subset_closure ⟨x,hx,rfl⟩,fun hn => ?_⟩
  have ht : q.imageClosure Y ≤ K := closure_minimal (image_subset_iff.mpr hn) K.isClosed
  exact hl.not_ge (((T.pairSystem U).domain_mono ht).trans (le_add_of_nonneg_right hc))

include hT hU in
/-- Two units of loss suffice even without restrictions on algebraic monodromy. -/
theorem pair_cuts_one : Cuts F (T.pull.plus U.pull).V 1 := by
  apply lift_cuts T U hT hU (by omega)
  refine (U.system.V.coupled_finite T.system.V (T.system.weight.trans U.system.weight.symm)).subset ?_
  rintro K ⟨h₁,h₂,hh⟩
  refine ⟨h₁,h₂,?_⟩
  unfold pairSystem at hh
  omega

include hT hU in
private theorem pair_cuts_large (ht : T.Simple) (hu : U.Simple) (h : T.Large) :
    Cuts F (T.pull.plus U.pull).V 0 := by
  apply lift_cuts T U hT hU le_rfl
  obtain ⟨x,D,hd⟩ := h
  let y := Classical.arbitrary (Space U.poles)
  obtain ⟨E⟩ := U.system.V.exists_monodromySplit_smooth (smooth U.poles) y
  simpa only [pairSystem,add_zero] using
    U.system.V.dual_finite T.system.V (T.system.weight.trans U.system.weight.symm) E D (hu y) (ht x) hd

include hT in
theorem cuts_zero : Cuts F T.pull.V 0 := by
  refine ⟨∅,finite_empty,by simp,?_⟩
  intro Z hz Y _ hd
  have hr (K : Subvariety B.X) : T.pull.V.data.a K = T.system.V.data.a (T.regular.imageClosure K) :=
    (T.system.V.pullback_ranks T.regular (smooth T.poles) K).2
  rw [hr Z,hr Y,show T.regular.imageClosure Z = _ from hT Z hz,add_zero] at hd
  exact (hd.not_ge (T.system.V.domain_mono (le_whole _))).elim

include hT hU in
theorem pair_cuts_zero (ht : T.Simple) (hu : U.Simple) (h : T = U ∨ T.Large ∨ U.Large) :
    Cuts F (T.pull.plus U.pull).V 0 := by
  rcases h with rfl | h | h
  · exact (T.cuts_zero hT).representation (representation_pair (.refl _) (.refl _))
  · exact T.pair_cuts_large U hT hU ht hu h
  exact (U.pair_cuts_large T hU hT hu ht h).representation
    (representation_pair (MovingField.right U.pull T.pull) (MovingField.left U.pull T.pull))

include hT in
theorem frozen_cuts (C : WeightedVariation B.M w) (hc : C.V.data.p (whole B.X) = 0) :
    Cuts F (C.plus T.pull).V 0 := by
  let x := Classical.arbitrary B.X
  let D := pullback ((model T.poles).regular_const B.M x) C
  let R : Term B w := ⟨T.poles,D.plus T.system,T.map,T.regular⟩
  have hr : ∀ Z ∈ F, R.Dominates Z := hT
  exact (R.cuts_zero hr).representation
    (representation_plus (C.freeze_quotient_of_period_zero B.smooth hc x).representation (.refl T.pull.V))

end Term

/-! ## Lists and fixed summands -/

variable {B : ModelObj} {w : ℤ} (L : List (Term B w))

/-- Dominance is required term by term and does not impose
independence of any two maps. -/
def dominant : Set (Subvariety B.X) := {Z | ∀ T ∈ L, T.Dominates Z}

def joint : WeightedVariation B.M w := sum (L.map Term.pull)

private theorem extend {K : List (Term B w)} {c : ℤ} (hk : K ⊆ L) (hs : ∀ T ∈ L, T.Simple)
    (hl : ∀ T ∈ L, T ∉ K → ∀ U ∈ L, T = U ∨ T.Large ∨ U.Large)
    (hc : Cuts (dominant L) (joint K).V c) : Cuts (dominant L) (joint L).V c := by
  have h : K.map Term.pull ⊆ L.map Term.pull := by
    intro U hu
    obtain ⟨T,ht,rfl⟩ := List.mem_map.mp hu
    exact List.mem_map.mpr ⟨T,hk ht,rfl⟩
  refine Cuts.extend (L.map Term.pull) (K.map Term.pull) h hc ?_
  intro V hv hv' W hw
  obtain ⟨T,ht,rfl⟩ := List.mem_map.mp hv
  obtain ⟨U,hu,rfl⟩ := List.mem_map.mp hw
  exact T.pair_cuts_zero U (fun _ hz => hz _ ht) (fun _ hz => hz _ hu) (hs _ ht) (hs _ hu)
    (hl _ ht (fun hh => hv' (List.mem_map.mpr ⟨T,hh,rfl⟩)) _ hu)

/-- At most one distinct term may have moving orbit dimension below two. -/
theorem cuts_zero (hs : ∀ T ∈ L, T.Simple)
    (hl : ∀ T ∈ L, ∀ U ∈ L, T = U ∨ T.Large ∨ U.Large) :
    Cuts (dominant L) (joint L).V 0 := by
  cases L with
  | nil =>
    refine ⟨∅,finite_empty,by simp,?_⟩
    intro Z _ Y hy hh
    have he := (PairDrop.eq_iff (B:=B) ([] : List (WeightedVariation B.M w)) hy).mpr (by simp)
    change (joint ([] : List (Term B w))).V.data.a Z = (joint ([] : List (Term B w))).V.data.a Y at he
    omega
  | cons U L =>
    refine extend (U :: L) (K:=[U]) (by simp) hs (fun T ht _ => hl T ht) ?_
    change Cuts _ (sum [U.pull]).V 0
    rw [sum_singleton]
    exact U.cuts_zero (F:=dominant (U :: L)) (fun _ hz => hz _ (List.mem_cons_self ..))

/-- Two distinct small terms are allowed for optimality and
for the maximal atypical family. -/
theorem cuts_one (hs : ∀ T ∈ L, T.Simple) {T U : Term B w} (ht : T ∈ L) (hu : U ∈ L)
    (hl : ∀ R ∈ L, R ≠ T → R ≠ U → R.Large) :
    Cuts (dominant L) (joint L).V 1 := by
  have hk : [T,U] ⊆ L := by simpa using And.intro ht hu
  refine extend L hk hs ?_ ?_
  · intro R hr hn W _
    exact Or.inr (Or.inl (hl R hr (fun h => hn (by simp [h])) (fun h => hn (by simp [h]))))
  have hm := T.pair_cuts_one U (F:=dominant L) (fun _ hz => hz _ ht) (fun _ hz => hz _ hu)
  change Cuts _ (T.pull.plus (sum [U.pull])).V _
  rwa [sum_singleton]

/-- A period-zero summand can have arbitrary orbit dimension. -/
theorem add_fixed {c : ℤ} (h : Cuts (dominant L) (joint L).V c)
    (C : WeightedVariation B.M w) (hc : C.V.data.p (whole B.X) = 0) :
    Cuts (dominant L) (C.plus (joint L)).V c := by
  refine Cuts.extend (C :: L.map Term.pull) (L.map Term.pull) (fun _ hu => List.mem_cons_of_mem _ hu) h ?_
  intro U hu hn T ht
  rcases List.mem_cons.mp hu with hu | hu
  swap
  · exact (hn hu).elim
  subst U
  rcases List.mem_cons.mp ht with ht | ht
  · subst T
    have ha : Cuts (dominant L) C.V 0 := by
      refine ⟨∅,finite_empty,by simp,?_⟩
      intro Z _ Y _ hr
      have hp := C.V.period_mono (le_whole Z)
      have hp' : 0 ≤ C.V.data.p Z := Int.natCast_nonneg _
      have hr' := C.V.domain_mono (le_whole Y)
      have hh := C.V.period_lt_of_domain_lt B.smooth (Y:=Z) (by omega)
      omega
    exact ha.representation (representation_pair (.refl _) (.refl _))
  obtain ⟨U,hu,rfl⟩ := List.mem_map.mp ht
  exact U.frozen_cuts (F:=dominant L) (fun _ hz => hz _ hu) C hc
end
end ZilberPink.Coordinates.Projected
