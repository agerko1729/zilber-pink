import ZilberPink.MovingPeriods.PeriodDepth
import ZilberPink.BKUJointStationary
import ZilberPink.HodgeHeight.AdditiveSums
import ZilberPink.Isolation.Projections
import ZilberPink.MovingPeriods.JointRanks
import ZilberPink.MovingPeriods.Powers

/-!
# Matching a tuple on separate parameter spaces

Allow each variation in a finite collection to move on its own
copy of the base. Restricting the resulting system to the diagonal
recovers the original list, with the same markings.

The orbit dimensions are assumed additive on the ambient base.
At a general point of an input of full orbit dimension, consider a
special member of the product containing the diagonal tuple. On
any slots where the period is constant, the *joint* orbit loss
must cover the sum of the generic codimensions of contraction.
If every nonempty subcollection falls short of that sum, the
member of exact point rank has no stationary orbit contribution.
-/

namespace ZilberPink.Coordinates.SeparateFactors

open Set Classical ModelObj WeightedVariation OwnEnvelope RelativeExcess OrbitLoss PairLoss
open private WeightedVariation.sum_domain_le from ZilberPink.HodgeHeight.AdditiveSums
open private OrbitLoss.relative_all from ZilberPink.Isolation.ExcludedPairs
open private JointCentralizer.period_zero from ZilberPink.BKUJointStationary
noncomputable section

variable {B : ModelObj} {H I K : Finset (WeightedVariation B.M 0)}
    {Y : Subvariety B.X} {z x : B.X}
local notation "W" => WeightedVariation B.M 0
local notation "E" => whole B.X

/-! ## Slots, diagonal and projections -/

/-- The factors are indexed by the members of K. -/
abbrev Space (B : ModelObj) (K : Finset (WeightedVariation B.M 0)) := origin.power B K.card

private def order (K : Finset W) : ↥K ≃ Fin K.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe K)

/-- Outside K the choice of value is immaterial. -/
def slot (K : Finset W) (U : W) : (Space B K).X → B.X :=
  if h : U ∈ K then origin.slot B K.card (order K ⟨U, h⟩) else fun _ => Classical.arbitrary B.X

theorem regular (K : Finset W) (U : W) : (Space B K).M.RegularInCharts B.M (slot K U) := by
  unfold slot
  split
  · exact origin.slot_regular B K.card _
  exact (Space B K).M.regular_const B.M _

theorem at_diagonal {K : Finset W} {U : W} (hu : U ∈ K) (x : B.X) :
    slot K U (diagonal B K.card x) = x := by
  rw [slot, dif_pos hu, slot_diagonal]

theorem ext {K : Finset W} {x y : (Space B K).X}
    (h : ∀ U ∈ K, slot K U x = slot K U y) : x = y := by
  refine slot_ext (B := B) (n := K.card) fun i => ?_
  obtain ⟨⟨U, hU⟩, rfl⟩ := (order K).surjective i
  simpa only [slot, dif_pos hU] using h U hU

private def pickIndex {I K : Finset W} (h : I ⊆ K) (i : Fin I.card) : Fin K.card :=
  order K ⟨((order I).symm i).val, h ((order I).symm i).property⟩

def pick {I K : Finset W} (h : I ⊆ K) : (Space B K).X → (Space B I).X :=
  selectSlots B I.card (pickIndex h)

theorem chooseSlots {I K : Finset W} (h : I ⊆ K) :
    (Space B K).M.RegularInCharts (Space B I).M (pick h) := regular_select B (pickIndex h)

theorem at_pick {I K : Finset W} (h : I ⊆ K) {U : W} (hu : U ∈ I) (x : (Space B K).X) :
    slot I U (pick h x) = slot K U x := by
  simp only [slot, dif_pos hu, dif_pos (h hu), pick, slot_select, pickIndex, Equiv.symm_apply_apply]

theorem pick_diagonal {I K : Finset W} (h : I ⊆ K) (x : B.X) :
    pick h (diagonal B K.card x) = diagonal B I.card x :=
  ext fun _ hu => (at_pick h hu _).trans ((at_diagonal (h hu) x).trans (at_diagonal hu x).symm)

def term (K : Finset W) (U : W) : WeightedVariation (Space B K).M 0 :=
  pullback (regular K U) U

def joint (K : Finset W) : WeightedVariation (Space B K).M 0 := sum (K.toList.map (term K))

theorem projects {K : Finset W} {U : W} (hu : U ∈ K) :
    (joint K).V.LocalHodgeRepresentation (term K U).V :=
  (quotient_of_mem (List.mem_map.mpr ⟨U, Finset.mem_toList.mpr hu, rfl⟩)).representation

theorem diagonal_joint (K : Finset W) :
    pullback (diagonal_regular B K.card) (joint K) = sum K.toList := by
  rw [joint, pullback_sum, List.map_map]
  congr 1
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro U hU
  exact pullback_eq_of_comp _ (regular K U) B.M.regular_id U
    (funext (at_diagonal (Finset.mem_toList.mp hU)))

theorem point_diagonal (K : Finset W) (x : B.X) :
    (joint K).V.pointOrbitRank (diagonal B K.card x) = (sum K.toList).V.pointOrbitRank x := by
  rw [← diagonal_joint K]
  rfl

theorem pick_term {I K : Finset W} (h : I ⊆ K) {U : W} (hu : U ∈ I) :
    pullback (chooseSlots h) (term I U) = term K U :=
  pullback_eq_of_comp _ (regular I U) (regular K U) U (funext (at_pick h hu))

theorem projects_joint {I K : Finset W} (h : I ⊆ K) :
    (joint K).V.LocalHodgeRepresentation (pullback (chooseSlots h) (joint I)).V := by
  rw [show joint I = sum (I.toList.map (term I)) from rfl, pullback_sum, List.map_map]
  refine representation_sum _ fun V hV => ?_
  obtain ⟨U, hu, rfl⟩ := List.mem_map.mp hV
  rw [Function.comp_apply, pick_term h (Finset.mem_toList.mp hu)]
  exact projects (h (Finset.mem_toList.mp hu))

/-- The dimension lost when forgetting slots is at most the sum of
their image dimensions. -/
private theorem images_dimension {A : ModelObj} (Z : Subvariety A.X)
    (D : Finset W) (q : W → A.X → B.X) (hq : ∀ U, A.M.RegularInCharts B.M (q U))
    {C : ModelObj} {f : A.X → C.X} (hf : A.M.RegularInCharts C.M f)
    (hi : ∀ x y, f x = f y → (∀ U ∈ D, q U x = q U y) → x = y) :
    sdim Z ≤ sdim (hf.imageClosure Z) + ∑ U ∈ D, sdim ((hq U).imageClosure Z) := by
  induction D using Finset.induction generalizing C with
  | empty =>
    rw [Finset.sum_empty, add_zero]
    exact (hf.sdim_imageClosure_eq_of_injOn Z (fun x _ y _ he => hi x y he (by simp))).ge
  | @insert U D hu ih =>
    let g := hf.segreMk (hq U)
    have hh := ih (C := C.product B) g (fun x y he hp => hi x y
      (congrArg (fun t : (C.product B).X => t.fst) he) (by
        intro V hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact congrArg (fun t : (C.product B).X => t.snd) he
        exact hp V hv))
    let T := C.M.productVariety B.M (hf.imageClosure Z) ((hq U).imageClosure Z)
    have hl : g.imageClosure Z ≤ T := closure_minimal (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨subset_closure ⟨x, hx, rfl⟩, subset_closure ⟨x, hx, rfl⟩⟩) T.isClosed
    have hb := (sdim_strictMono (C.product B).smooth.1).monotone hl
    rw [Finset.sum_insert hu, ← add_assoc]
    exact hh.trans (add_le_add_left (hb.trans_eq (C.M.sdim_productVariety B.M _ _)) _)

theorem codimension {I K : Finset W} (h : I ⊆ K) (Z : Subvariety (Space B K).X) :
    sdim (whole (Space B I).X) - sdim ((chooseSlots h).imageClosure Z) +
      ∑ U ∈ K \ I, (sdim (whole B.X) - sdim ((regular K U).imageClosure Z)) ≤
    sdim (whole (Space B K).X) - sdim Z := by
  have hi := images_dimension (A := Space B K) (B := B) Z (K \ I) (slot K) (regular K)
    (C := Space B I) (chooseSlots h) (fun x y he hp => ext (B := B) (K := K) (fun U hu => by
      by_cases ht : U ∈ I
      · rw [← at_pick h ht x, ← at_pick h ht y, he]
      exact hp U (Finset.mem_sdiff.mpr ⟨hu, ht⟩)))
  have dim (T : Finset W) : sdim (whole (Space B T).X) = ∑ _ ∈ T, sdim (whole B.X) := by
    rw [origin.dim_power, origin_dimension, zero_add, Finset.sum_const, nsmul_eq_mul]
  rw [dim, dim, Finset.sum_sub_distrib, ← Finset.sum_sdiff h]
  omega

/-! ## A common relative open for all subcollections -/

/-- Simplicity is over the rationals. Neatness is not required. -/
def MovingSimple (z : B.X) (H : Finset W) : Prop :=
  ∀ U ∈ H, NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)) ∧
    U.V.OrbitFromMonodromy

theorem additive_rank (ha : Additive (B := B) H) (hk : K ⊆ H) :
    (sum K.toList).V.data.a E = ∑ U ∈ K, U.V.data.a E := by
  rw [ha K.toList (by rwa [Finset.toList_toFinset]) K.nodup_toList, Finset.sum_map_toList]

theorem domain_diagonal (K : Finset W) (Y : Subvariety B.X) :
    (joint K).V.data.a ((diagonal_regular B K.card).imageClosure Y) = (sum K.toList).V.data.a Y := by
  rw [← diagonal_joint K]
  exact ((joint K).V.pullback_ranks _ (Space B K).smooth Y).2.symm

theorem generic_joint (ha : Additive (B := B) H) (hk : K ⊆ H) :
    (joint K).V.data.a (whole (Space B K).X) = (sum K.toList).V.data.a E := by
  apply le_antisymm
  · have h := WeightedVariation.sum_domain_le (B := Space B K) (K.toList.map (term K)) (whole (Space B K).X)
    rw [List.map_map, Finset.sum_map_toList] at h
    rw [additive_rank ha hk]
    refine h.trans (Finset.sum_le_sum (fun U _ => ?_))
    exact ((U.V.pullback_ranks (regular K U) B.smooth _).2.le).trans (U.V.domain_mono (le_whole _))
  rw [← domain_diagonal K E]
  exact (joint K).V.domain_mono (le_whole _)

/-- The weak codimension bound for all members through the diagonal
point with positive period on every slot. -/
def MovingBound (K : Finset W) (x : B.X) : Prop :=
  ∀ Z : Subvariety (Space B K).X, diagonal B K.card x ∈ (Z : Set (Space B K).X) →
    (∀ U ∈ K, 0 < (term K U).V.data.p Z) →
    (sum K.toList).V.data.a E - (joint K).V.restrictedMonodromyRank (A := Space B K) Z ≤
      sdim (whole (Space B K).X) - sdim Z

private theorem open_bound (hf : MovingSimple (B := B) z H) (ha : Additive (B := B) H)
    (hy : (sum H.toList).V.data.a Y = (sum H.toList).V.data.a E) (hk : K ⊆ H) :
    ∃ O : Set B.X, IsOpen O ∧ ((Y : Set B.X) ∩ O).Nonempty ∧
      ∀ x ∈ (Y : Set B.X) ∩ O, MovingBound K x := by
  let C := Space B K
  let L := K.toList.map (term K)
  let b := diagonal B K.card z
  have h : ∀ V ∈ L, NoProperRationalIdeal (lieSpace (V.V.rational_algebraicMonodromy b)) ∧
      V.V.OrbitFromMonodromy := by
    intro V hv
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hv
    have hu := Finset.mem_toList.mp hU
    have hs : Function.Surjective (slot K U) := fun x => ⟨diagonal B K.card x, at_diagonal hu x⟩
    have he := U.V.pullback_monodromy_lie_of_dense (A := C) (B := B) (regular K U) hs.denseRange b
    rw [show slot K U b = z from at_diagonal hu z] at he
    exact ⟨(congrArg NoProperRationalIdeal he).mpr (hf U (hk hu)).1,
      NeatPower.orbit_pullback (A := C) (B := B) U.V (hf U (hk hu)).2 (regular K U) hs.denseRange⟩
  have hm := sum_orbitFromMonodromy (B := C) L (fun V hv => (h V hv).2)
  have hd := (sum L).V.factors_detect (B := C) (.refl _) (hm.at_point b).le h
  obtain ⟨O, ho, hn, hO⟩ := hd.open_positive_rank hm
  let f := diagonal_regular B K.card
  have hY : (joint K).V.data.a (f.imageClosure Y) = (joint K).V.data.a (whole C.X) :=
    (domain_diagonal K Y).trans ((rank_eq_subset hy hk).trans (generic_joint ha hk).symm)
  obtain ⟨t, ht, ht'⟩ := hn (f.imageClosure Y) hY
  obtain ⟨_, hu, x, hx, rfl⟩ := mem_closure_iff.mp ht O ho ht'
  refine ⟨diagonal B K.card ⁻¹' O, ho.preimage f.continuous, ⟨x, hx, hu⟩, fun y hy' Z hz hp => ?_⟩
  have hh := hO Z ⟨_, hz, hy'.2⟩ (by
    intro V hv
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hv
    exact hp U (Finset.mem_toList.mp hU))
  change (joint K).V.data.a (whole (Space B K).X) - sdim (whole (Space B K).X) ≤
    (joint K).V.restrictedMonodromyRank (A := Space B K) Z - sdim Z at hh
  rw [generic_joint ha hk] at hh
  omega

/-- Lower bounds for the moving dimensions on products and for
the codimensions of contracted members in each factor. -/
def BoundsOn (H : Finset W) (Y : Subvariety B.X) (x : B.X) : Prop :=
  (∀ K ⊆ H, MovingBound K x) ∧ ∀ U ∈ H, U.V.PeriodCodimAt (B := B) x (U.V.periodDepth (B := B) Y)

/-- One open meeting Y suffices even when the tested subcollection
is chosen after the point. -/
theorem simultaneous (hf : MovingSimple (B := B) z H) (ha : Additive (B := B) H)
    (hy : (sum H.toList).V.data.a Y = (sum H.toList).V.data.a E) :
    ∃ O : Set B.X, IsOpen O ∧ ((Y : Set B.X) ∩ O).Nonempty ∧
      ∀ x ∈ (Y : Set B.X) ∩ O, BoundsOn (B := B) H Y x := by
  obtain ⟨O, ho, hn, hO⟩ := OrbitLoss.relative_all fun i : ↥H.powerset =>
    open_bound hf ha hy (Finset.mem_powerset.mp i.property)
  obtain ⟨G, hg, hg', hG⟩ := OrbitLoss.relative_all fun i : ↥H =>
    i.val.V.generic_contracted_codimension (B := B) Y
  refine ⟨O ∩ G, ho.inter hg, Y.isIrreducible.2 _ _ ho hg hn hg', ?_⟩
  exact fun x hx => ⟨fun K hk => hO x ⟨hx.1, hx.2.1⟩ ⟨K, Finset.mem_powerset.mpr hk⟩,
    fun U hu => (hG x ⟨hx.1, hx.2.2⟩ ⟨U, hu⟩).1⟩

/-! ## Codimension consumed by constant periods -/

theorem monodromy_pick (h : I ⊆ K) (Z : Subvariety (Space B K).X) :
    (joint I).V.restrictedMonodromyRank (A := Space B I) ((chooseSlots h).imageClosure Z) ≤
      (joint K).V.restrictedMonodromyRank (A := Space B K) Z := by
  rw [← (joint I).V.pullback_restrictedMonodromyRank (A := Space B I) (B := Space B K) (chooseSlots h) Z]
  exact (projects_joint h).restricted_monodromy_le (B := Space B K) Z

theorem period_pick (h : I ⊆ K) (Z : Subvariety (Space B K).X)
    {U : WeightedVariation B.M 0} (hu : U ∈ I) :
    (term I U).V.data.p ((chooseSlots h).imageClosure Z) = (term K U).V.data.p Z := by
  rw [← (term I U).V.pullback_period (chooseSlots h) (Space B I).smooth Z, ← pick_term h hu]
  rfl

theorem diagonal_image (h : I ⊆ K) {Z : Subvariety (Space B K).X}
    (hz : diagonal B K.card x ∈ (Z : Set (Space B K).X)) :
    diagonal B I.card x ∈ ((chooseSlots h).imageClosure Z : Set (Space B I).X) :=
  subset_closure ⟨_, hz, pick_diagonal h x⟩

private theorem stationary_rank (h : I ⊆ K) {Z : Subvariety (Space B K).X}
    (hz : diagonal B K.card x ∈ (Z : Set (Space B K).X))
    (hp : ∀ U ∈ I, (term K U).V.data.p Z = 0) :
    (sum I.toList).V.pointOrbitRank x + (joint K).V.restrictedMonodromyRank (A := Space B K) Z ≤
      (joint K).V.data.a Z := by
  let T := (chooseSlots h).imageClosure Z
  have ht : (joint I).V.data.p T = 0 := by
    apply JointCentralizer.period_zero (B := Space B I) T
    intro V hv
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hv
    exact (period_pick h Z (Finset.mem_toList.mp hU)).trans (hp U (Finset.mem_toList.mp hU))
  have hr : (sum I.toList).V.pointOrbitRank x ≤ (joint I).V.data.a T :=
    ((joint I).V.domain_isGreatest T).2 ⟨_, diagonal_image h hz, point_diagonal I x⟩
  have hm := FrozenPower.stationary_le (B := Space B K) (joint K) (pullback (chooseSlots h) (joint I))
    (projects_joint h) (((joint I).V.pullback_period (chooseSlots h) (Space B I).smooth Z).trans ht)
  have he := ((joint I).V.pullback_ranks (chooseSlots h) (Space B I).smooth Z).2
  exact (add_le_add_left (hr.trans_eq he.symm) _).trans hm

/-- A joint bound. The cost of contracted slots adds to the moving
codimension needed by the remaining slots. -/
theorem contracted_rank (ha : Additive (B := B) H) (hb : BoundsOn (B := B) H Y x) (hk : K ⊆ H)
    {Z : Subvariety (Space B K).X} (hs : Z ∈ (joint K).V.data.special)
    (hz : diagonal B K.card x ∈ (Z : Set (Space B K).X))
    (hi : I ⊆ K) (hm : ∀ U ∈ I, 0 < (term K U).V.data.p Z)
    (hp : ∀ U ∈ K \ I, (term K U).V.data.p Z = 0) :
    ∑ U ∈ K \ I, U.V.periodDepth (B := B) Y ≤
      (sum (K \ I).toList).V.data.a E - (sum (K \ I).toList).V.pointOrbitRank x := by
  have hr := hb.1 I (hi.trans hk) _ (diagonal_image hi hz) (by
    intro U hu
    rw [period_pick hi Z hu]
    exact hm U hu)
  have hc := codimension hi Z
  have hd := ((joint K).V.data_bounds (Space B K).smooth).codim_le hs (le_whole Z)
  change sdim (whole (Space B K).X) - sdim Z ≤
    (joint K).V.data.a (whole (Space B K).X) - (joint K).V.data.a Z at hd
  rw [generic_joint ha hk] at hd
  have h₁ := monodromy_pick hi Z
  have h₂ := stationary_rank (Finset.sdiff_subset : K \ I ⊆ K) hz hp
  have h₃ : ∑ U ∈ K \ I, U.V.periodDepth (B := B) Y ≤
      ∑ U ∈ K \ I, (sdim E - sdim ((regular K U).imageClosure Z)) := by
    refine Finset.sum_le_sum fun U hu => ?_
    have hU := (Finset.mem_sdiff.mp hu).1
    have hl := hb.2 U (hk hU) ((regular K U).imageClosure Z)
      (subset_closure ⟨_, hz, at_diagonal hU x⟩)
      ((U.V.pullback_period (regular K U) B.smooth Z).symm.trans (hp U hu))
    omega
  have he : (sum (K \ I).toList).V.data.a E + (sum I.toList).V.data.a E = (sum K.toList).V.data.a E := by
    rw [additive_rank ha (Finset.sdiff_subset.trans hk), additive_rank ha (hi.trans hk), additive_rank ha hk,
      Finset.sum_sdiff hi]
  omega

/-- Contractions are excluded on every nonempty subcollection,
including the whole collection being tested. -/
def BelowDepth (K : Finset (WeightedVariation B.M 0)) (Y : Subvariety B.X) (x : B.X) : Prop :=
  ∀ D ⊆ K, D.Nonempty → PairLoss.score (point x) Y D < ∑ U ∈ D, U.V.periodDepth (B := B) Y

private theorem all_move (ha : Additive (B := B) H) (hy : (sum H.toList).V.data.a Y = (sum H.toList).V.data.a E)
    (hb : BoundsOn (B := B) H Y x) (hk : K ⊆ H) (hl : BelowDepth K Y x)
    {Z : Subvariety (Space B K).X} (hs : Z ∈ (joint K).V.data.special)
    (hz : diagonal B K.card x ∈ (Z : Set (Space B K).X)) :
    ∀ U ∈ K, 0 < (term K U).V.data.p Z := by
  let I := K.filter fun U => 0 < (term K U).V.data.p Z
  have hi : I ⊆ K := Finset.filter_subset ..
  have hp (U) (hu : U ∈ K \ I) : (term K U).V.data.p Z = 0 :=
    le_antisymm (not_lt.mp fun e => (Finset.mem_sdiff.mp hu).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, e⟩)) (Int.natCast_nonneg _)
  have he := contracted_rank ha hb hk hs hz hi (fun _ h => (Finset.mem_filter.mp h).2) hp
  intro U hu
  by_contra hn
  have hh : U ∈ K \ I := Finset.mem_sdiff.mpr ⟨hu, fun h => hn (Finset.mem_filter.mp h).2⟩
  have hh' := hl (K \ I) Finset.sdiff_subset ⟨U, hh⟩
  rw [PairLoss.score, PairLoss.loss, rank_eq_subset hy (Finset.sdiff_subset.trans hk),
    Variation.domain_point] at hh'
  exact hh'.not_ge he

/-- The special member realizing the rank at a diagonal tuple has
full moving orbit rank if every subcollection passes the strict test. -/
theorem exact_moving (ha : Additive (B := B) H)
    (hy : (sum H.toList).V.data.a Y = (sum H.toList).V.data.a E)
    (hb : BoundsOn (B := B) H Y x) (hk : K ⊆ H) (hl : BelowDepth K Y x) :
    ∃ Z ∈ (joint K).V.data.special, diagonal B K.card x ∈ (Z : Set (Space B K).X) ∧
      (joint K).V.pointOrbitRank (diagonal B K.card x) = (joint K).V.data.a Z ∧
      (joint K).V.restrictedMonodromyRank (A := Space B K) Z = (joint K).V.data.a Z ∧
      ∀ U ∈ K, 0 < (term K U).V.data.p Z := by
  let t := diagonal B K.card x
  let V := (joint K).V
  obtain ⟨Z, hs, hz, he⟩ := V.exists_special_above (Space B K).smooth.1 (point t)
  have hp := all_move ha hy hb hk hl hs (hz rfl)
  refine ⟨Z, hs, hz rfl, (V.domain_point t).symm.trans (V.domain_eq_smooth (Space B K).smooth hz he.symm), ?_, hp⟩
  have hc := hb.1 K hk Z (hz rfl) hp
  have hv := (V.data_bounds (Space B K).smooth).codim_le hs (le_whole Z)
  change sdim (whole (Space B K).X) - sdim Z ≤
    (joint K).V.data.a (whole (Space B K).X) - (joint K).V.data.a Z at hv
  rw [generic_joint ha hk] at hv
  exact le_antisymm ((V.restrictedMonodromyRank_bounds (A := Space B K) Z).2) (by omega)

/-! ## Equality on proper projections of a minimal isolated loss -/

private theorem period_list (L : List W) (Y : Subvariety B.X) :
    (sum L).V.data.p Y ≤ (L.map fun U => U.V.data.p Y).sum := by
  induction L with
  | nil => exact (JointCentralizer.period_zero (B := B) (w := 0) Y [] (by simp)).le
  | cons U L ih => exact (period_plus_le U (sum L) Y).trans (add_le_add_right ih _)

theorem period_subadditive (K : Finset W) (Y : Subvariety B.X) :
    (sum K.toList).V.data.p Y ≤ ∑ U ∈ K, U.V.data.p Y := by
  simpa only [Finset.sum_map_toList] using (period_list K.toList Y)

/-- Equality in all three bounds on a proper projection. -/
def Saturated (K : Finset W) (Y : Subvariety B.X) (x : B.X) : Prop :=
  score (point x) Y K = (sum K.toList).V.data.p Y ∧
    (sum K.toList).V.data.p Y = ∑ U ∈ K, U.V.data.p Y ∧
    ∀ U ∈ K, U.V.data.p Y = U.V.data.p E

/-- At a proper projection the sharp contraction bound fails
exactly at this equality boundary. -/
theorem saturated_iff (hx : x ∈ isolatedLow (B := B) H Y) (hk : K ⊂ H) :
    Saturated K Y x ↔ ∑ U ∈ K, U.V.periodDepth (B := B) Y ≤ score (point x) Y K := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    rw [h₁, h₂]
    exact Finset.sum_le_sum fun U hu => ((U.V.periodDepth_eq_iff Y).mpr (h₃ U hu)).le
  intro h
  have h₁ := (isolated_projection hx hk).1
  have h₂ := period_subadditive K Y
  have he (U : W) (_ : U ∈ K) := (U.V.periodDepth_bounds (B := B) Y).1
  have h₃ := Finset.sum_le_sum he
  refine ⟨by omega, by omega, fun U hu => (U.V.periodDepth_eq_iff Y).mp ?_⟩
  refine le_antisymm ?_ (he U hu)
  by_contra! ha
  have := Finset.sum_lt_sum he ⟨U, hu, ha⟩
  omega

theorem belowDepth_iff (hx : x ∈ isolatedLow (B := B) H Y) (hk : K ⊆ H) :
    BelowDepth K Y x ↔
      (K = H → H.Nonempty → score (point x) Y H < ∑ U ∈ H, U.V.periodDepth (B := B) Y) ∧
      ∀ D ⊆ K, D ⊂ H → D.Nonempty → ¬ Saturated D Y x := by
  constructor
  · intro h
    exact ⟨fun he => h H he.ge, fun D hd hl hn hs => (h D hd hn).not_ge ((saturated_iff hx hl).mp hs)⟩
  rintro ⟨h, h'⟩ D hd hn
  rcases (show D ≤ H from hd.trans hk).eq_or_lt with rfl | hl
  · exact h (le_antisymm hk hd) hn
  exact lt_of_not_ge (fun he => h' D hd hl hn ((saturated_iff hx hl).mpr he))

/-- If each period shrinks on the input, even equality of a proper
sublist's loss and period dimension causes no loss of control. -/
theorem belowDepth_of_shrinks (hx : x ∈ isolatedLow (B := B) H Y) (hk : K ⊆ H)
    (hp : ∀ U ∈ K, U.V.data.p Y < U.V.data.p E)
    (hh : K = H → score (point x) Y H < ∑ U ∈ H, U.V.periodDepth (B := B) Y) :
    BelowDepth K Y x :=
  (belowDepth_iff hx hk).mpr ⟨fun he _ => hh he, fun _ hd _ ⟨U, hu⟩ hs => (hp U (hd hu)).ne (hs.2.2 U hu)⟩

/-- If every individual period shrinks on a full-period input, the
test for the entire set of slots holds automatically when the total
excess is less than the number of slots. -/
theorem belowDepth_of_excess (hx : x ∈ isolatedLow (B := B) H Y)
    (hp : ∀ U ∈ H, U.V.data.p Y < U.V.data.p E)
    (hy : (sum H.toList).V.data.p Y = sdim Y)
    (he : (sum H.toList).V.data.e Y - (sum H.toList).V.pointOrbitRank x < H.card) :
    BelowDepth H Y x := by
  refine belowDepth_of_shrinks hx (fun _ h => h) hp (fun _ => ?_)
  have hl : ∑ U ∈ H, (U.V.data.p Y + 1) ≤ ∑ U ∈ H, U.V.periodDepth (B := B) Y := by
    refine Finset.sum_le_sum fun U hu => ?_
    have := (U.V.periodDepth_bounds Y).1
    have hn : U.V.periodDepth (B := B) Y ≠ U.V.data.p Y :=
      fun h => (hp U hu).ne ((U.V.periodDepth_eq_iff Y).mp h)
    omega
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hl
  have := period_subadditive H Y
  rw [Variation.source_defect_sdim] at he
  rw [score, loss, Variation.domain_point]
  omega

/-- A test using a common lower bound for the individual depths.
Proper projections with at least two slots are covered by minimality.
This test can also apply when the input is the whole base. -/
theorem belowDepth_of_dimension (hx : x ∈ isolatedLow (B := B) H Y) {c : ℤ}
    (hd : sdim Y < 2 * c) (hp : ∀ U ∈ H, c ≤ U.V.periodDepth (B := B) Y)
    (hu : ∀ U ∈ H, U.V.data.a Y - U.V.pointOrbitRank x < c)
    (he : score (point x) Y H < H.card * c) : BelowDepth H Y x := by
  intro D hD hn
  have hsum : (D.card : ℤ) * c ≤ ∑ U ∈ D, U.V.periodDepth (B := B) Y := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (fun U (hi : U ∈ D) => hp U (hD hi)))
  apply lt_of_lt_of_le _ hsum
  rcases (show D ≤ H from hD).eq_or_lt with rfl | hl
  · exact he
  by_cases hh : D.card = 1
  · obtain ⟨U, rfl⟩ := Finset.card_eq_one.mp hh
    rw [Finset.card_singleton, Nat.cast_one, one_mul,
      score_singleton (singleton_subset_iff.mpr hx.1.1) U, loss, Variation.domain_point]
    exact hu U (hD (Finset.mem_singleton_self _))
  have hpos := Finset.card_pos.mpr hn
  have hcard : (2 : ℤ) ≤ D.card := by omega
  have hnonneg : 0 ≤ sdim Y := Int.natCast_nonneg _
  exact (hx.2 D hl).trans_lt (hd.trans_le (mul_le_mul_of_nonneg_right hcard (by omega)))

end
end ZilberPink.Coordinates.SeparateFactors
