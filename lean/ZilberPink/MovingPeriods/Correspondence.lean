import ZilberPink.ClosedAtypicalComponents
import ZilberPink.FFPeriodZero
import ZilberPink.FrozenPowerPeriod
import ZilberPink.GenericFiberComparison
import ZilberPink.MKPeriod
import ZilberPink.MovingPeriods.Density
import ZilberPink.OrbitLoss.Defect
import ZilberPink.PeriodOrderRepresentation
import ZilberPink.SliceDominanceDense
import ZilberPink.SpinSweepRanks

/-!
# From fiber matches to dominant correspondences

A rank comparison at each point may use unrelated matchings.
Countability gives one dominant correspondence for each input
on which both ranks agree with that of the joint system.
-/

namespace ZilberPink.Coordinates
open Set WeightedVariation
noncomputable section
set_option maxHeartbeats 350000
variable {A B : ModelObj} {r s : ℕ} {w : ℤ}

theorem Variation.LocalHodgeRepresentation.equal_on {V : Variation A.M r} {W : Variation A.M s}
    (h : V.LocalHodgeRepresentation W) {Y : Subvariety A.X} (hy : V.data.a Y ≤ W.data.a Y) :
    (∀ Z ≤ Y, V.data.a Z = W.data.a Z) ∧ V.data.p Y = W.data.p Y := by
  have hr (Z : Subvariety A.X) (hz : Z ≤ Y) : V.data.a Z = W.data.a Z := by
    have := h.increment A.smooth hz
    have := h.orbit_le Z
    omega
  refine ⟨hr,le_antisymm ?_ (h.period_le A.smooth Y)⟩
  have hd := h.period_defect_le (B:=A) Y
  unfold Data.δ at hd
  have := hr Y le_rfl
  omega

namespace WeightedVariation
variable (U : WeightedVariation A.M w) (T : WeightedVariation B.M w)
local notation "D" => A.product B
local notation "F" => A.M.regular_fst B.M
local notation "G" => A.M.regular_snd B.M
local notation "W" => WeightedVariation.V (externalPair (A:=A) (B:=B) U T)

def EqualMatches : Prop :=
  ∀ x : A.X, ∃ y : B.X, U.OrbitMatch (A:=A) (B:=B) T x y ∧ U.V.pointOrbitRank x = T.V.pointOrbitRank y

def AgreeOn (Z : Subvariety (A.product B).X) : Prop :=
  (W).data.a Z ≤ (U.V.pullback F).data.a Z ∧ (W).data.a Z ≤ (T.V.pullback G).data.a Z

variable {U T}

theorem EqualMatches.correspondence (h : U.EqualMatches (A:=A) (B:=B) T) (Y : Subvariety A.X) :
    ∃ Z : Subvariety (A.product B).X, (F).imageClosure Z = Y ∧ U.AgreeOn (A:=A) (B:=B) T Z := by
  letI := (A.product B).M.noetherian
  let S (H : Subvariety (A.product B).X) :=
    (H : Set (A.product B).X) ∩ ProjectiveModel.Product.fst ⁻¹' (Y : Set A.X)
  have hc (H) : IsClosed (S H) := H.isClosed.inter (Y.isClosed.preimage (F).continuous)
  let R := (⋃ H ∈ (W).data.special, maximalMembers (inside (S H))) ∩ {Z | U.AgreeOn (A:=A) (B:=B) T Z}
  have hr : R.Countable :=
    (((W).countable_special_smooth (D).smooth ((W).closedTransported (D).smooth)).biUnion
      fun H _ => (finite_maximalMembers_inside (hc H)).countable).mono inter_subset_left
  have ht : (Y : Set A.X) ⊆ locus ((F).imageClosure '' R) := by
    intro x hx
    obtain ⟨y,hy,he⟩ := h x
    let z : (A.product B).X := ⟨x,y⟩
    obtain ⟨H,hH,hz,hmax⟩ := (W).exists_special_above (D).smooth.1 (point z)
    obtain ⟨Z,hZ,hz'⟩ := exists_maximal_inside (hc H)
      (show point z ∈ inside (S H) from singleton_subset_iff.mpr ⟨hz rfl,hx⟩)
    have hu : (W).data.a Z ≤ T.V.pointOrbitRank y :=
      ((W).domain_mono (hZ.1.trans inter_subset_left)).trans_eq
        (((W).domain_eq_smooth (D).smooth hz hmax.symm).symm.trans (((W).domain_point z).trans hy))
    have ha := ((U.V.pullback F).domain_isGreatest Z).2 ⟨z,hz' rfl,rfl⟩
    have hb := ((T.V.pullback G).domain_isGreatest Z).2 ⟨z,hz' rfl,rfl⟩
    have hR : Z ∈ R := ⟨mem_iUnion₂.mpr ⟨H,hH,hZ⟩,(hu.trans_eq he.symm).trans ha,hu.trans hb⟩
    exact mem_iUnion₂.mpr ⟨_,⟨Z,hR,rfl⟩,subset_closure ⟨z,hz' rfl,rfl⟩⟩
  obtain ⟨_,⟨Z,⟨hs,hZ⟩,rfl⟩,he⟩ := covered_by_one A (hr.image _) ht
  obtain ⟨H,_,hH⟩ := mem_iUnion₂.mp hs
  exact ⟨Z,le_antisymm (closure_minimal (image_subset_iff.mpr (hH.1.trans inter_subset_right)) Y.isClosed) he,hZ⟩

variable {Z : Subvariety (A.product B).X}

theorem AgreeOn.period (h : U.AgreeOn T Z) :
    U.V.data.p ((F).imageClosure Z) = T.V.data.p ((G).imageClosure Z) := by
  let L : WeightedVariation (A.product B).M w := pullback F U
  let R : WeightedVariation (A.product B).M w := pullback G T
  have hl := ((MovingField.left L R).equal_on (A:=D) (Y:=Z) h.1).2
  have hr := ((MovingField.right L R).equal_on (A:=D) (Y:=Z) h.2).2
  exact (U.V.pullback_period F A.smooth Z).symm.trans
    ((hl.symm.trans hr).trans (T.V.pullback_period G B.smooth Z))

/-- The common orbit increment does not change after adjoining any
other system on the product. -/
theorem AgreeOn.adjoin (h : U.AgreeOn T Z) (C : WeightedVariation (A.product B).M w)
    {z : (A.product B).X} (hz : z ∈ (Z : Set (A.product B).X)) :
    ((pullback F U).plus C).V.pointOrbitRank z = ((pullback G T).plus C).V.pointOrbitRank z := by
  let L : WeightedVariation (A.product B).M w := pullback F U
  let R : WeightedVariation (A.product B).M w := pullback G T
  have hp : point z ≤ Z := singleton_subset_iff.mpr hz
  have hl := ((MovingField.left L R).equal_on (A:=D) (Y:=Z) h.1).1 _ hp
  have hr := ((MovingField.right L R).equal_on (A:=D) (Y:=Z) h.2).1 _ hp
  rw [Variation.domain_point,Variation.domain_point] at hl hr
  exact (point_rank_plus_of_representation (MovingField.left L R) (.refl C.V) z hl rfl).symm.trans
    (point_rank_plus_of_representation (MovingField.right L R) (.refl C.V) z hr rfl)

end WeightedVariation

end
end ZilberPink.Coordinates

/-!
## Transferring density at the stationary orbit dimension

The same comparison applies with a fixed Hodge structure on both sides.
Density lifts to a dominant correspondence by constructibility. We
push that density to the other image closure, where the periods agree.
-/

namespace ZilberPink.Coordinates.WeightedVariation
open Set
noncomputable section

variable {A B : ModelObj} {w : ℤ}
variable {U : WeightedVariation A.M w} {T : WeightedVariation B.M w}
local notation "D" => A.product B
local notation "F" => A.M.regular_fst B.M
local notation "G" => A.M.regular_snd B.M

theorem rank_of_stationary (C : WeightedVariation A.M w) (hc : C.V.data.p (whole A.X) = 0) (x : A.X) :
    C.V.pointOrbitRank x = C.V.data.a (whole A.X) := by
  rw [← C.V.domain_point]
  exact C.V.domain_eq_smooth A.smooth (le_whole _) (C.V.group_eq_of_period_zero_smooth A.smooth hc (le_whole _))

private theorem freeze_sum (C : WeightedVariation A.M w) (hc : C.V.data.p (whole A.X) = 0) (x : A.X) :
    SpinSweep.Preserves (B := A) (U.plus C) (U.plus (C.freeze x)) :=
  (SpinSweep.Preserves.of_both (U:=U) (V:=U) (.refl _) (.refl _)).plus
    (SpinSweep.Preserves.of_both (U:=C) (V:=C.freeze x)
      (C.quotient_freeze_of_period_zero A.smooth hc x).representation
      (C.freeze_quotient_of_period_zero A.smooth hc x).representation)

theorem AgreeOn.constant {Z : Subvariety (A.product B).X} (h : U.AgreeOn T Z)
    (C : WeightedVariation A.M w) (hc : C.V.data.p (whole A.X) = 0) (x : A.X)
    {z : (A.product B).X} (hz : z ∈ (Z : Set (A.product B).X)) :
    (U.plus C).V.pointOrbitRank z.fst =
      (T.plus (pullback (B.M.regular_const A.M x) C)).V.pointOrbitRank z.snd := by
  have he := h.adjoin (pullback F (C.freeze x)) hz
  exact ((freeze_sum (A:=A) (U:=U) C hc x).point_eq z.fst).trans he

/-- Density of points at or below the rank of the stationary part
bounds the joint orbit dimension by that rank plus the period dimension. -/
def StationaryBound (U : WeightedVariation A.M w) : Prop :=
  ∀ C : WeightedVariation A.M w, C.V.data.p (whole A.X) = 0 → ∀ Y : Subvariety A.X,
    (Y : Set A.X) ⊆ closure {x ∈ (Y : Set A.X) | (U.plus C).V.pointOrbitRank x ≤ C.V.data.a (whole A.X)} →
    (U.plus C).V.data.a Y ≤ C.V.data.a (whole A.X) + U.V.data.p Y

theorem EqualMatches.pullback (h : U.EqualMatches (A:=A) (B:=B) T) {P : ModelObj} {f : P.X → A.X}
    (hf : P.M.RegularInCharts A.M f) : (pullback hf U).EqualMatches (A:=P) (B:=B) T :=
  fun x => h (f x)

theorem EqualMatches.transfer (h : U.EqualMatches (A:=A) (B:=B) T) (ht : T.StationaryBound (A:=B)) :
    U.StationaryBound (A:=A) := by
  intro C hc Y hd
  obtain ⟨Z,hY,hZ⟩ := h.correspondence Y
  let Q := (G).imageClosure Z
  let x := Classical.arbitrary A.X
  let E := WeightedVariation.pullback (B.M.regular_const A.M x) C
  have he : E.V.data.p (whole B.X) = 0 := by
    have hp := C.V.pullback_period (B.M.regular_const A.M x) A.smooth (whole B.X)
    have hl := C.V.period_mono (le_whole ((B.M.regular_const A.M x).imageClosure (whole B.X)))
    exact le_antisymm (hp.le.trans (hl.trans_eq hc)) (Int.natCast_nonneg _)
  have ha : E.V.data.a (whole B.X) = C.V.data.a (whole A.X) :=
    (E.rank_of_stationary (A:=B) he (Classical.arbitrary B.X)).symm.trans (C.rank_of_stationary (A:=A) hc x)
  have hz (z : (A.product B).X) (hm : z ∈ (Z : Set (A.product B).X)) :
      (U.plus C).V.pointOrbitRank z.fst = (T.plus E).V.pointOrbitRank z.snd := hZ.constant C hc x hm
  have hq (z : (A.product B).X) (hm : z ∈ (Z : Set (A.product B).X)) :
      z.snd ∈ (Q : Set B.X) := subset_closure ⟨z,hm,rfl⟩
  have hr : (U.plus C).V.data.a Y ≤ (T.plus E).V.data.a Q := by
    rw [←hY,←((U.plus C).V.pullback_ranks F A.smooth Z).2]
    obtain ⟨z,hz',hv⟩ := (((U.plus C).V.pullback F).domain_isGreatest Z).1
    exact hv.symm.le.trans ((hz z hz').le.trans (((T.plus E).V.domain_isGreatest Q).2 ⟨z.snd,hq z hz',rfl⟩))
  have hper : U.V.data.p Y = T.V.data.p Q := hY ▸ hZ.period
  rw [←ha,hper]
  apply hr.trans (ht E he Q ?_)
  let H := {x ∈ (Y : Set A.X) | (U.plus C).V.pointOrbitRank x ≤ C.V.data.a (whole A.X)}
  have hs : H ⊆ ((F).imageClosure Z : Set A.X) := by rw [hY];exact fun _ ha => ha.1
  have hh := (F).closure_preimage_dense Z hs (show ((F).imageClosure Z : Set A.X) ⊆ closure H by rwa [hY])
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨z,hm,rfl⟩
  apply map_mem_closure (G).continuous (hh.symm ▸ hm)
  rintro t ⟨hu,_,hv⟩
  exact ⟨hq t hu,(hz t hu).symm.le.trans (hv.trans_eq ha.symm)⟩

end
end ZilberPink.Coordinates.WeightedVariation

/-!
## The stationary rank after a regular pullback

A pullback can acquire new stationary directions. Include its fixed
adjoint in the stationary summand before applying the density bound.
The argument needs no neatness hypothesis.
-/

namespace ZilberPink.Coordinates.SpinSweep.Preserves
open Set WeightedVariation
noncomputable section

variable {B : ModelObj} {w : ℤ} {A : WeightedVariation B.M w} {U C : WeightedVariation B.M 0}

theorem floor (h : Preserves (B := B) A (U.plus C)) (hc : C.V.data.p (whole B.X) = 0)
    (hb : U.StationaryBound (A := B)) :
    A.V.FloorRigidity (B := B) (A.V.data.a (whole B.X) - A.V.restrictedMonodromyRank (whole B.X)) := by
  intro Y hd
  let c := A.V.data.a (whole B.X) - A.V.restrictedMonodromyRank (whole B.X)
  obtain ⟨z,_,hz⟩ := JointGrowth.nonempty_of_dense hd
  obtain ⟨D⟩ := A.V.exists_monodromySplit_smooth B.smooth z
  let F := C.plus D.fixed.weighted
  have hF : F.V.data.p (whole B.X) = 0 :=
    (congrFun (ShortPower.period_plus_fixed (A := B) C D.fixed.weighted D.zero) _).trans hc
  have hr : A.V.LocalHodgeRepresentation F.V := representation_pair
    (h.represents.trans (MovingField.right U C)) (A.V.endSubsystem_representation B.smooth z D.fixed)
  have ha : F.V.data.a (whole B.X) = c := by
    have hs := hr.orbit_le (point z)
    rw [Variation.domain_point,Variation.domain_point,F.rank_of_stationary (A := B) hF z] at hs
    refine le_antisymm (hs.trans hz) ?_
    have hi : B.M.regular_id.imageClosure (whole B.X) = whole B.X := by
      apply SetLike.coe_injective
      change closure (id '' univ) = univ
      simp
    have hm := (A.V.restrictedMonodromyRank_eq B.M.regular_id hi z).trans (D.orbitRank_at z)
    have ht := D.moving.variation.directSum_domain_le D.fixed.variation rfl (whole B.X)
    change D.joint.V.data.a (whole B.X) ≤ _ at ht
    rw [D.orbit,←hm] at ht
    exact (sub_le_iff_le_add'.mpr ht).trans ((MovingField.right C D.fixed.weighted).orbit_le _)
  have hu := h.represents.trans (MovingField.left U C)
  have hJ : Preserves (B := B) A (U.plus F) := by
    have hp := representation_pair hu hr
    have hq : (U.plus F).V.LocalHodgeRepresentation (U.plus C).V :=
      representation_plus (.refl _) (MovingField.left C D.fixed.weighted)
    exact ⟨hp,fun Z => le_antisymm ((h.orbit Z).le.trans (hq.orbit_le Z)) (hp.orbit_le Z)⟩
  have hg : (Y : Set B.X) ⊆ closure {x ∈ (Y : Set B.X) | (U.plus F).V.pointOrbitRank x ≤ F.V.data.a (whole B.X)} :=
    hd.trans (closure_mono fun x hx => ⟨hx.1, (hJ.point_eq x).ge.trans (hx.2.trans_eq ha.symm)⟩)
  have ht := hb F hF Y hg
  rw [←hJ.orbit,ha] at ht
  exact ht.trans (add_le_add_right (hu.period_le B.smooth Y) c)

theorem pullback_floor (h : Preserves (B := B) A (U.plus C)) (hc : C.V.data.p (whole B.X) = 0)
    {D : ModelObj} {f : D.X → B.X} (hf : D.M.RegularInCharts B.M f)
    (hb : (pullback hf U).StationaryBound (A := D)) :
    (A.V.pullback hf).FloorRigidity (B := D)
      ((A.V.pullback hf).data.a (whole D.X) - (A.V.pullback hf).restrictedMonodromyRank (whole D.X)) := by
  have hp : Preserves (B := D) (pullback hf A) (pullback hf (U.plus C)) :=
    ⟨h.represents.pullback hf,fun Y => ((A.V.pullback_ranks hf B.smooth Y).2.trans
      (h.orbit _)).trans ((U.plus C).V.pullback_ranks hf B.smooth Y).2.symm⟩
  rw [pullback_plus] at hp
  refine hp.floor ?_ hb
  exact le_antisymm ((C.V.pullback_period hf B.smooth _).le.trans ((C.V.period_mono (le_whole _)).trans_eq hc))
    (Int.natCast_nonneg _)

end
end ZilberPink.Coordinates.SpinSweep.Preserves

/-!
## Period optima at moving orbit codimension at most one

The density test holds without a codimension restriction. It gives
finiteness of period optima on any input whose period dimension is
at least the monodromy orbit dimension minus one, even if its
stationary contribution exceeds that of the ambient base.
-/

namespace ZilberPink.Coordinates
open WeightedVariation SpinSweep
noncomputable section
variable {A B : ModelObj} {w : ℤ} {S : WeightedVariation A.M w} {U C : WeightedVariation A.M 0}
    {T : WeightedVariation B.M 0}

theorem SpinSweep.Preserves.moving_of_match (h : Preserves (B:=A) S (U.plus C))
    (hc : C.V.data.p (whole A.X) = 0) (hm : U.EqualMatches (A:=A) (B:=B) T)
    (ht : T.StationaryBound (A:=B)) : S.V.MovingRigidity (B:=A) := by
  refine Variation.MovingRigidity.of_pieces fun Y => ?_
  let P := AnchorSpread.piece A Y
  exact h.pullback_floor hc P.regular ((hm.pullback P.regular).transfer ht)

end
end ZilberPink.Coordinates
