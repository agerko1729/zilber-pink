import ZilberPink.BKUAnchorSlots
import ZilberPink.MovingPeriods.Sections
import ZilberPink.Geometric.PeriodZero

/-!
# Orbit rank under simultaneous replacement of two summands

At a single point, adjoining a summand costs less when more of the
joint Hodge structure is already present. The restriction of the
derived Lie algebra gives this inequality without assuming that the
two groups are independent.
-/

namespace ZilberPink.Coordinates.PowerRank

open WeightedVariation MovingField PairGain
noncomputable section

variable {B : ModelObj} {w : ℤ}
local notation "S" => WeightedVariation B.M w

theorem point_le {U V : S} (h : U.V.LocalHodgeRepresentation V.V) (x : B.X) :
    V.V.pointOrbitRank x ≤ U.V.pointOrbitRank x := by
  letI := B.M.t1
  rw [← V.V.domain_point, ← U.V.domain_point]
  exact h.orbit_le _

theorem point_eq {U V : S} (h : U.V.LocalHodgeRepresentation V.V)
    (g : V.V.LocalHodgeRepresentation U.V) (x : B.X) :
    U.V.pointOrbitRank x = V.V.pointOrbitRank x :=
  le_antisymm (point_le g x) (point_le h x)

private theorem commute (U V : S) (x : B.X) :
    (U.plus V).V.pointOrbitRank x = (V.plus U).V.pointOrbitRank x :=
  point_eq (representation_pair (right U V) (left U V))
    (representation_pair (right V U) (left V U)) x

theorem increment_le (C : S) {U V : S} (h : U.V.LocalHodgeRepresentation V.V) (x : B.X) :
    (C.plus U).V.pointOrbitRank x - (C.plus V).V.pointOrbitRank x ≤
      U.V.pointOrbitRank x - V.V.pointOrbitRank x := by
  have hu : U.V.LocalHodgeRepresentation (U.plus V).V := representation_pair (.refl _) h
  have he := point_eq hu (left U V) x
  have he' := point_eq (representation_plus (U := C) (U' := C) (.refl _) hu)
    (representation_plus (.refl _) (left U V)) x
  have hb : (C.plus (U.plus V)).V.pointOrbitRank x - (U.plus V).V.pointOrbitRank x ≤
      (C.plus V).V.pointOrbitRank x - V.V.pointOrbitRank x := by
    rw [rank_restriction, rank_restriction, restriction_plus]
    exact Filtered.rank_mono _ inf_le_right
  omega

theorem pair_le {U V T Z : S} (h : U.V.LocalHodgeRepresentation T.V)
    (g : V.V.LocalHodgeRepresentation Z.V) (x : B.X) :
    (U.plus V).V.pointOrbitRank x - (T.plus Z).V.pointOrbitRank x ≤
      (U.V.pointOrbitRank x - T.V.pointOrbitRank x) +
      (V.V.pointOrbitRank x - Z.V.pointOrbitRank x) := by
  have h₁ := increment_le V h x
  have h₂ := increment_le T g x
  rw [commute V U, commute V T] at h₁
  omega

private theorem distribute (C U V : S) (x : B.X) :
    ((C.plus U).plus (C.plus V)).V.pointOrbitRank x =
      (C.plus (U.plus V)).V.pointOrbitRank x := by
  have hl := left (C.plus U) (C.plus V)
  have hr := right (C.plus U) (C.plus V)
  have hc := left C (U.plus V)
  have hp := right C (U.plus V)
  exact point_eq
    (representation_pair (hl.trans (left C U))
      (representation_pair (hl.trans (right C U)) (hr.trans (right C V))))
    (representation_pair (representation_pair hc (hp.trans (left U V)))
      (representation_pair hc (hp.trans (right U V)))) x

theorem relative_pair_le (C : S) {U V T Z : S} (h : U.V.LocalHodgeRepresentation T.V)
    (g : V.V.LocalHodgeRepresentation Z.V) (x : B.X) :
    (C.plus (U.plus V)).V.pointOrbitRank x - (C.plus (T.plus Z)).V.pointOrbitRank x ≤
      ((C.plus U).V.pointOrbitRank x - (C.plus T).V.pointOrbitRank x) +
      ((C.plus V).V.pointOrbitRank x - (C.plus Z).V.pointOrbitRank x) := by
  rw [← distribute C U V, ← distribute C T Z]
  exact pair_le (representation_plus (.refl _) h) (representation_plus (.refl _) g) x

end
end ZilberPink.Coordinates.PowerRank

/-!
## Relative orbit dimensions on powers

The represented system retained in a slot can depend on the slot.
All the comparisons use the same period-zero summand. Its orbit
dimension is charged only once in the unconditioned bound.
-/

namespace ZilberPink.Coordinates.PowerRank

open ModelObj WeightedVariation
noncomputable section

variable {B : ModelObj} {w : ℤ} {k : ℕ}
local notation "S" => WeightedVariation B.M w

theorem sum_represents (U V : Fin k → S) (h : ∀ i, (U i).V.LocalHodgeRepresentation (V i).V) :
    (sum (List.ofFn U)).V.LocalHodgeRepresentation (sum (List.ofFn V)).V := by
  induction k with
  | zero =>
    rw [List.ofFn_zero, List.ofFn_zero]
    exact .refl _
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact representation_plus (h 0) (ih _ _ fun i => h i.succ)

theorem relative_sum_le (C : S) (U V : Fin k → S)
    (h : ∀ i, (U i).V.LocalHodgeRepresentation (V i).V) (x : B.X) :
    (C.plus (sum (List.ofFn U))).V.pointOrbitRank x - (C.plus (sum (List.ofFn V))).V.pointOrbitRank x ≤
      ∑ i, ((C.plus (U i)).V.pointOrbitRank x - (C.plus (V i)).V.pointOrbitRank x) := by
  induction k with
  | zero =>
    rw [List.ofFn_zero, List.ofFn_zero, sub_self, Fin.sum_univ_zero]
  | succ k ih =>
    let A := fun i : Fin k => U i.succ
    let D := fun i : Fin k => V i.succ
    have ht (i : Fin k) : (A i).V.LocalHodgeRepresentation (D i).V := h i.succ
    rw [List.ofFn_succ, List.ofFn_succ, Fin.sum_univ_succ]
    exact (relative_pair_le C (h 0) (sum_represents A D ht) x).trans
      (add_le_add_right (ih A D ht) _)

def mixed (T : Fin k → S) : WeightedVariation (origin.power B k).M w :=
  sum (List.ofFn fun i => pullback (origin.slot_regular B k i) (T i))

theorem mixed_const (W : S) : mixed (fun _ : Fin k => W) = origin.joint B W k := by
  unfold mixed joint slotList
  rw [List.ofFn_eq_map]

theorem joint_represents (W : S) (T : Fin k → S) (h : ∀ i, W.V.LocalHodgeRepresentation (T i).V) :
    (origin.joint B W k).V.LocalHodgeRepresentation (mixed T).V := by
  rw [← mixed_const W]
  exact sum_represents _ _ fun i => (h i).pullback (origin.slot_regular B k i)

theorem mixed_period_zero (T : Fin k → S) (Z : Subvariety (origin.power B k).X)
    (h : ∀ i, (T i).V.data.p ((origin.slot_regular B k i).imageClosure Z) = 0) :
    (mixed T).V.data.p Z = 0 := by
  let L := List.ofFn fun i => pullback (origin.slot_regular B k i) (T i)
  have he : JointCentralizer.stationary Z L = L := by
    apply List.filter_eq_self.mpr
    intro U hU
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hU
    exact decide_eq_true (((T i).V.pullback_period (origin.slot_regular B k i) B.smooth Z).trans (h i))
  change (sum L).V.data.p Z = 0
  rw [← he]
  exact JointCentralizer.stationary_period Z L

private theorem frozen_pair (C U : S) (hc : C.V.data.p (whole B.X) = 0) (z x : B.X) :
    ((C.freeze z).plus U).V.pointOrbitRank x = (C.plus U).V.pointOrbitRank x :=
  point_eq (representation_plus (C.freeze_quotient_of_period_zero B.smooth hc z).representation (.refl _))
    (representation_plus (C.quotient_freeze_of_period_zero B.smooth hc z).representation (.refl _)) x

theorem mixed_le_sum (C : S) (U T : Fin k → S) (hc : C.V.data.p (whole B.X) = 0)
    (h : ∀ i, (U i).V.LocalHodgeRepresentation (T i).V) (x : (origin.power B k).X)
    {b : Fin k → ℤ} (hb : ∀ i, (C.plus (U i)).V.pointOrbitRank (origin.slot B k i x) ≤
      (C.plus (T i)).V.pointOrbitRank (origin.slot B k i x) + b i) :
    (mixed U).V.pointOrbitRank x ≤ (mixed T).V.pointOrbitRank x + C.V.data.a (whole B.X) + ∑ i, b i := by
  let D := origin.power B k
  let z := Classical.arbitrary B.X
  let K := pullback (D.M.regular_const B.M z) C
  let F := fun i => origin.slot_regular B k i
  have he (i : Fin k) (V : S) :
      (K.plus (pullback (F i) V)).V.pointOrbitRank x = (C.plus V).V.pointOrbitRank (origin.slot B k i x) :=
    frozen_pair C V hc z _
  have hu := relative_sum_le K (fun i => pullback (F i) (U i)) (fun i => pullback (F i) (T i))
    (fun i => (h i).pullback (F i)) x
  have hr : (K.plus (mixed U)).V.pointOrbitRank x - (K.plus (mixed T)).V.pointOrbitRank x ≤ ∑ i, b i := by
    refine hu.trans (Finset.sum_le_sum fun i _ => ?_)
    rw [he, he]
    exact sub_le_iff_le_add'.mpr (hb i)
  have hl := point_le (MovingField.right K (mixed U)) x
  have hk : K.V.pointOrbitRank x ≤ C.V.data.a (whole B.X) :=
    (C.V.domain_isGreatest (whole B.X)).2 ⟨z, Set.mem_univ _, rfl⟩
  letI := D.M.t1
  have hd : (K.plus (mixed T)).V.pointOrbitRank x ≤ K.V.pointOrbitRank x + (mixed T).V.pointOrbitRank x := by
    rw [← Variation.domain_point, ← Variation.domain_point, ← Variation.domain_point]
    exact K.V.directSum_domain_le (mixed T).V (K.weight.trans (mixed T).weight.symm) _
  omega

theorem joint_le_sum (C W : S) (T : Fin k → S) (hc : C.V.data.p (whole B.X) = 0)
    (h : ∀ i, W.V.LocalHodgeRepresentation (T i).V) (x : (origin.power B k).X)
    {b : Fin k → ℤ} (hb : ∀ i, (C.plus W).V.pointOrbitRank (origin.slot B k i x) ≤
      (C.plus (T i)).V.pointOrbitRank (origin.slot B k i x) + b i) :
    (origin.joint B W k).V.pointOrbitRank x ≤ (mixed T).V.pointOrbitRank x + C.V.data.a (whole B.X) + ∑ i, b i := by
  rw [← mixed_const W]
  exact mixed_le_sum C (fun _ => W) T hc h x hb

end
end ZilberPink.Coordinates.PowerRank

/-!
## Using one of the slots as the common summand

The first slot costs only its own difference of orbit ranks.
Every remaining slot is compared with the first slot present.
-/

namespace ZilberPink.Coordinates.PowerRank

open WeightedVariation
noncomputable section

variable {B : ModelObj} {w : ℤ} {n : ℕ}
local notation "S" => WeightedVariation B.M w

theorem head_sum_le (U T : Fin (n+1) → S)
    (h : ∀ i, (U i).V.LocalHodgeRepresentation (T i).V) (x : B.X) :
    (sum (List.ofFn U)).V.pointOrbitRank x - (sum (List.ofFn T)).V.pointOrbitRank x ≤
      (U 0).V.pointOrbitRank x - (T 0).V.pointOrbitRank x + ∑ i : Fin n,
        (((U 0).plus (U i.succ)).V.pointOrbitRank x - ((U 0).plus (T i.succ)).V.pointOrbitRank x) := by
  let A := fun i : Fin n => U i.succ
  let D := fun i : Fin n => T i.succ
  have hu := relative_sum_le (U 0) A D (fun i => h i.succ) x
  have ht := pair_le (V := sum (List.ofFn D)) (Z := sum (List.ofFn D)) (h 0) (.refl _) x
  rw [List.ofFn_succ, List.ofFn_succ]
  change ((U 0).plus (sum (List.ofFn A))).V.pointOrbitRank x -
    ((T 0).plus (sum (List.ofFn D))).V.pointOrbitRank x ≤ (U 0).V.pointOrbitRank x -
      (T 0).V.pointOrbitRank x + ∑ i, (((U 0).plus (A i)).V.pointOrbitRank x -
        ((U 0).plus (D i)).V.pointOrbitRank x)
  omega

end
end ZilberPink.Coordinates.PowerRank

/-!
## Defect on powers through mutually optimal fibers

Fixing one coordinate permits successive cuts by coordinate fibers.
At each cut the loss of orbit dimension exceeds the codimension
of the cut.
-/

namespace ZilberPink.Coordinates.FrozenPower

open Set RankSections ModelObj WeightedVariation RelativeExcess
noncomputable section

variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w) {k : ℕ}
local notation "D" => origin.power B k
local notation "J" => WeightedVariation.V (origin.joint B W k)
local notation "Slot" => origin.slot B k
local notation "Reg" => origin.slot_regular B k

def Mutual (q : (origin.power B k).X) : Prop :=
  ∀ i j, Slot j q ∈ optimalPoints (W.V.frozenPair (Slot i q)) (whole B.X)

theorem represents_slot (i : Fin k) : (J).LocalHodgeRepresentation (W.V.pullback (Reg i)) :=
  (quotient_of_mem (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩ :
    pullback (Reg i) W ∈ origin.slotList B W k)).representation

variable {q : (origin.power B k).X} {Y : Subvariety (origin.power B k).X}

private theorem fixed_rank (i j : Fin k) {u : B.X}
    (h : ∀ z ∈ (Y : Set (D).X), Slot i z = u) :
    ((pullback (Reg i) W).plus (pullback (Reg j) W)).V.data.a Y =
      (W.V.frozenPair u).data.a ((Reg j).imageClosure Y) := by
  let R := ((pullback (Reg i) W).plus (pullback (Reg j) W)).V
  let T := (W.V.frozenPair u).pullback (Reg j)
  have he (z) (hz : z ∈ (Y : Set (D).X)) : R.pointOrbitRank z = T.pointOrbitRank z := by
    change (W.V.frozenPair (Slot i z)).pointOrbitRank (Slot j z) = (W.V.frozenPair u).pointOrbitRank (Slot j z)
    rw [h z hz]
  rw [← ((W.V.frozenPair u).pullback_ranks (Reg j) B.smooth Y).2]
  change R.data.a Y = T.data.a Y
  exact ((R.domain_isGreatest Y).unique (by rw [image_congr he]; exact T.domain_isGreatest Y))

private theorem constant_image (j : Fin k) (hq : q ∈ (Y : Set (D).X))
    (h : ∀ z ∈ (Y : Set (D).X), Slot j z = Slot j q) :
    (Reg j).imageClosure Y = point (Slot j q) :=
  le_antisymm (closure_minimal (image_subset_iff.mpr h) (point (Slot j q)).isClosed)
    (singleton_subset_iff.mpr (subset_closure (mem_image_of_mem _ hq)))

/-- Every positive-dimensional enlargement with a constant coordinate has
strictly greater defect than the tuple. -/
theorem constant_strict (hm : Mutual (B := B) W q) (i : Fin k)
    (hy : point q < Y) (hc : ∀ z ∈ (Y : Set (D).X), Slot i z = Slot i q) :
    (J).data.e (point q) < (J).data.e Y := by
  letI := (D).M.noetherian
  letI : WellFoundedLT (Subvariety (D).X) :=
    StrictMono.wellFoundedLT (f := fun Z : Subvariety (D).X =>
      (⟨Z, Z.isClosed⟩ : TopologicalSpace.Closeds (D).X)) (fun _ _ h => h)
  induction Y using (wellFounded_lt (α := Subvariety (D).X)).induction with
  | h Y ih =>
    have hq : q ∈ (Y : Set (D).X) := hy.le rfl
    obtain ⟨j, z, hz, hj⟩ : ∃ j z, z ∈ (Y : Set (D).X) ∧ Slot j z ≠ Slot j q := by
      by_contra! hn
      exact hy.not_ge (fun z hz => slot_ext (fun j => hn j z hz))
    let p := Reg j
    obtain ⟨K, hK, hqK⟩ := exists_maximal_inside (p.closed_fiberIn Y (Slot j q))
      (show point q ∈ inside _ from singleton_subset_iff.mpr ⟨hq, rfl⟩)
    have hl : K < Y := lt_iff_le_not_ge.mpr
      ⟨hK.1.trans inter_subset_left, fun h => hj (hK.1 (h hz)).2⟩
    have hc' (t) (ht : t ∈ (K : Set (D).X)) := hc t (hl.le ht)
    have hle : (J).data.e (point q) ≤ (J).data.e K := by
      rcases hqK.eq_or_lt with he|ht
      · exact (congrArg _ he).le
      exact (ih K hl ht hc').le
    apply hle.trans_lt
    have ht : point (Slot j q) < p.imageClosure Y := lt_iff_le_not_ge.mpr
      ⟨singleton_subset_iff.mpr (subset_closure (mem_image_of_mem _ hq)),
        fun h => hj (h (subset_closure (mem_image_of_mem _ hz)))⟩
    have ho := (hm i j).2 (p.imageClosure Y) (le_whole _) ht
    have hd := p.fiber_dim hK
    have hr := (representation_pair (U := pullback (Reg i) W) (W := pullback (Reg j) W)
      (represents_slot W i) (represents_slot W j)).increment (D).smooth hl.le
    rw [fixed_rank W i j hc, fixed_rank W i j hc',
      constant_image j (hqK rfl) (fun _ ht => (hK.1 ht).2)] at hr
    rw [Variation.source_defect_sdim, Variation.source_defect_sdim, B.point_dim] at ho
    rw [Variation.source_defect_sdim, Variation.source_defect_sdim]
    omega

end
end ZilberPink.Coordinates.FrozenPower

/-!
## Orbit dimensions that stay fixed on a subvariety

The stationary contribution to a sum is subadditive. It bounds the
rank of any represented system with zero period dimension there.
-/

namespace ZilberPink.Coordinates.FrozenPower

open Set ModelObj WeightedVariation
open private Variation.empty_orbit from ZilberPink.Geometric.Factors
open private WeightedVariation.stationary_add_moving from ZilberPink.Geometric.PeriodZero
noncomputable section

variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w) {k : ℕ}

theorem stationary_le (T : WeightedVariation B.M w) (h : W.V.LocalHodgeRepresentation T.V)
    {Y : Subvariety B.X} (hp : T.V.data.p Y = 0) :
    T.V.data.a Y + W.V.restrictedMonodromyRank Y ≤ W.V.data.a Y := by
  let P := AnchorSpread.piece B Y
  let x := Classical.arbitrary P.B.X
  have he : (T.V.pullback P.regular).data.p (whole P.B.X) = 0 := by
    rwa [T.V.pullback_period P.regular B.smooth _, P.image_of_whole]
  have hl : (T.V.pullback P.regular).data.a (whole P.B.X) + W.V.restrictedMonodromyRank Y ≤
      ((T.plus W).V.pullback P.regular).data.a (whole P.B.X) :=
    WeightedVariation.stationary_add_moving (B := P.B) (pullback P.regular T) (pullback P.regular W) x he
  rw [(T.V.pullback_ranks P.regular B.smooth _).2,
    ((T.plus W).V.pullback_ranks P.regular B.smooth _).2, P.image_of_whole] at hl
  exact hl.trans ((representation_pair (W := W) h (.refl _)).orbit_le Y)

private theorem stationary_sum (Y : Subvariety B.X) (U : Fin k → WeightedVariation B.M w) :
    (sum (List.ofFn U)).V.data.a Y - (sum (List.ofFn U)).V.restrictedMonodromyRank Y ≤
      ∑ i, ((U i).V.data.a Y - (U i).V.restrictedMonodromyRank Y) := by
  induction k with
  | zero =>
    rw [List.ofFn_zero, Fin.sum_univ_zero]
    change (empty B.M w).V.data.a Y - (empty B.M w).V.restrictedMonodromyRank Y ≤ 0
    rw [Variation.empty_orbit]
    exact sub_nonpos.mpr ((Int.natCast_nonneg _).trans ((empty B.M w).V.restrictedMonodromyRank_bounds Y).1)
  | succ k ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    exact ((Variation.plus_monodromy_bounds (U 0) (sum (List.ofFn fun j => U j.succ)) Y).2).trans
      (add_le_add_right (ih (fun j => U j.succ)) _)

local notation "D" => origin.power B k
local notation "J" => WeightedVariation.V (origin.joint B W k)
local notation "Reg" => origin.slot_regular B k
variable (Y : Subvariety (origin.power B k).X)

theorem stationary_power :
    (J).data.a Y - (J).restrictedMonodromyRank Y ≤
      ∑ i, (W.V.data.a ((Reg i).imageClosure Y) - W.V.restrictedMonodromyRank ((Reg i).imageClosure Y)) := by
  have hs := stationary_sum (B := D) Y (fun i => pullback (Reg i) W)
  rw [List.ofFn_eq_map] at hs
  refine hs.trans_eq (Finset.sum_congr rfl (fun i _ => ?_))
  exact congrArg₂ (· - ·) (W.V.pullback_ranks (Reg i) B.smooth Y).2
    (W.V.pullback_restrictedMonodromyRank (Reg i) Y)

theorem flat_power (T : Fin k → WeightedVariation B.M w)
    (ht : ∀ i, W.V.LocalHodgeRepresentation (T i).V)
    (hp : ∀ i, (T i).V.data.p ((Reg i).imageClosure Y) = 0)
    {q : (origin.power B k).X} (hq : q ∈ (Y : Set (D).X)) :
    (sum (List.ofFn fun i => pullback (Reg i) (T i))).V.pointOrbitRank q +
      (J).restrictedMonodromyRank Y ≤ (J).data.a Y := by
  let U := List.ofFn fun i => pullback (Reg i) (T i)
  have he : (J).LocalHodgeRepresentation (sum U).V := PowerRank.joint_represents W T ht
  have hj : (sum U).V.data.p Y = 0 := PowerRank.mixed_period_zero T Y hp
  have ha := ((sum U).V.domain_isGreatest Y).2 ⟨q, hq, rfl⟩
  exact (add_le_add_left ha _).trans (stationary_le (B := D) (origin.joint B W k) (sum U) he hj)

theorem generic_slot (ha : (J).data.a Y = (J).data.a (whole (D).X)) (i : Fin k) :
    W.V.data.a ((Reg i).imageClosure Y) = W.V.data.a (whole B.X) := by
  have he : (Reg i).imageClosure (whole (D).X) = whole B.X := by
    apply le_antisymm (le_whole _)
    intro y _
    exact subset_closure ⟨OwnEnvelope.diagonal B k y, mem_univ _, OwnEnvelope.slot_diagonal k i y⟩
  have h := (represents_slot W i).increment (D).smooth (le_whole Y)
  rw [ha, (W.V.pullback_ranks (Reg i) B.smooth _).2, (W.V.pullback_ranks (Reg i) B.smooth _).2, he] at h
  exact le_antisymm (W.V.domain_mono (le_whole _)) (by omega)

end
end ZilberPink.Coordinates.FrozenPower
