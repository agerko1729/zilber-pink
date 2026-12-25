import ZilberPink.BKUAnchorFiberEnvelope
import ZilberPink.BKUAnchorSlots
import ZilberPink.FrozenOneOptima
import ZilberPink.Geometric.Factors
import ZilberPink.Geometric.Families
import ZilberPink.Isolation.Projections
import ZilberPink.MovingPeriods.Regularity
import ZilberPink.UFFiberDimension

/-!
# Expected codimension on special loci of tuples

For a d-dimensional input consider the (d+2)-fold power of the ambient
base. Intersect each special locus of the external sum with the input
power away from the diagonals. Together with a bound on moving orbit losses,
expected codimension excludes strict drops on positive-dimensional
members and bounds the number of point drops after fixing an anchor.
-/

namespace ZilberPink.Coordinates.FrozenOne

open Set ModelObj WeightedVariation
open private Variation.frozenPair_lower from ZilberPink.Geometric.Families

noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w)
local notation "E" => whole B.X

/-- Test expected codimension only for configurations meeting the
open of tuples with pairwise distinct coordinates. -/
def ManySection (d : ℕ) (C : Subvariety B.X) : Prop :=
  ∀ T ∈ (origin.joint B W (d+2)).V.data.special, ∀ Z ≤ T,
    (∀ z ∈ (Z : Set (origin.power B (d+2)).X), ∀ i, origin.slot B (d+2) i z ∈ (C : Set B.X)) →
    (∃ z ∈ (Z : Set (origin.power B (d+2)).X), Function.Injective (fun i => origin.slot B (d+2) i z)) →
    ((d : ℤ)+2)*(sdim E-d) ≤ sdim T - sdim Z

/-- Orbit losses in ambient codimension at most d cost at least as
much source dimension. -/
def MovingBound (d : ℕ) : Prop :=
  ∀ Y, sdim E - d ≤ sdim Y →
    W.V.restrictedMonodromyRank E - W.V.restrictedMonodromyRank Y ≤ sdim E - sdim Y

theorem movingBound_of_full (d : ℕ) (hm : W.V.restrictedMonodromyRank E ≤ sdim E)
    (hp : ∀ Y, W.V.data.p Y = sdim Y) : MovingBound (B := B) W d := by
  intro Y _
  exact sub_le_sub hm ((hp Y).symm.le.trans (W.V.restrictedMonodromyRank_bounds Y).1)

private theorem dimension_power_le (k : ℕ) (Z : Subvariety (origin.power B k).X) (b : ℤ)
    (h : ∀ i, ∃ Y : Subvariety B.X, sdim Y ≤ b ∧
      ∀ x ∈ (Z : Set (origin.power B k).X), origin.slot B k i x ∈ (Y : Set B.X)) :
    sdim Z ≤ (k : ℤ)*b := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul, ←origin_dimension]
    exact (sdim_strictMono origin.smooth.1).monotone (le_whole Z)
  | succ k ih =>
    let D := origin.power B k
    let X := (D.M.regular_fst B.M).imageClosure Z
    obtain ⟨Y, hY, hy⟩ := h 0
    have hX : sdim X ≤ (k : ℤ)*b := by
      refine ih X (fun i => ?_)
      obtain ⟨T, hT, ht⟩ := h i.succ
      refine ⟨T, hT, closure_minimal ?_ (T.isClosed.preimage (origin.slot_regular B k i).continuous)⟩
      rintro _ ⟨z, hz, rfl⟩
      exact ht z hz
    have hle : Z ≤ D.M.productVariety B.M X Y := fun z hz => ⟨subset_closure ⟨z, hz, rfl⟩, hy z hz⟩
    refine ((sdim_strictMono (D.product B).smooth.1).monotone hle).trans ?_
    refine (D.M.sdim_productVariety B.M X Y).le.trans ?_
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add hX hY

variable {W} {d : ℕ} {C : Subvariety B.X} {u : B.X}

private theorem tuple_projection {b : ℤ} {T Z : Subvariety (origin.power B (d+2)).X}
    (hle : Z ≤ T) (hr : (origin.joint B W (d+2)).V.data.a Z = (origin.joint B W (d+2)).V.data.a T)
    (hu : ∀ z ∈ (Z : Set (origin.power B (d+2)).X), z.snd = u)
    (hd : ((d : ℤ)+2)*(sdim E-d) + ((d : ℤ)+1)*b ≤ sdim T) :
    ∃ (i : Fin (d+1)) (Y : Subvariety B.X),
      (∀ z ∈ (Z : Set (origin.power B (d+2)).X), origin.slot B (d+2) i.succ z ∈ (Y : Set B.X)) ∧
      sdim E-d+b ≤ sdim Y ∧ ∃ z ∈ (Z : Set (origin.power B (d+2)).X),
        (W.V.frozenPair u).data.a Y ≤ (W.V.frozenPair u).pointOrbitRank (origin.slot B (d+2) i.succ z) := by
  let D := origin.power B (d+1)
  let L := origin.power B (d+2)
  let J := origin.joint B W (d+2)
  let g := origin.slot_regular B (d+2)
  let U (i : Fin (d+2)) := pullback (g i) W
  have rep (i : Fin (d+2)) : J.V.LocalHodgeRepresentation (U i).V :=
    (quotient_of_mem (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩ :
      U i ∈ origin.slotList B W (d+2))).representation
  letI := L.M.noetherian
  let p : L.M.RegularInCharts D.M (fun v => v.fst) := D.M.regular_fst B.M
  let f : L.M.RegularInCharts B.M (fun v => v.snd) := D.M.regular_snd B.M
  obtain ⟨z, hz, ez⟩ := (J.V.domain_isGreatest Z).1
  obtain ⟨A, hA, hl⟩ := exists_maximal_inside (f.closed_fiberIn T u)
    (show Z ∈ inside _ from fun t ht => ⟨hle ht, hu t ht⟩)
  by_contra hn
  let F := W.V.frozenPair u
  have hproj (i : Fin (d+1)) : ∃ Y : Subvariety B.X, sdim Y ≤ sdim E-d+b-1 ∧
      ∀ x ∈ (p.imageClosure A : Set D.X), origin.slot B (d+1) i x ∈ (Y : Set B.X) := by
    let q := g i.succ
    let Y := q.imageClosure A
    let R := ((U 0).plus (U i.succ)).V
    have he : R.pointOrbitRank z = R.data.a T :=
      (representation_pair (rep 0) (rep i.succ)).max_of_max L.smooth (hle hz) (ez.trans hr)
    have hh (t : L.X) (ht : t.snd = u) : R.pointOrbitRank t =
        F.pointOrbitRank (origin.slot B (d+2) i.succ t) := by
      change (W.V.frozenPair t.snd).pointOrbitRank _ = _
      rw [ht]
    have hr' : F.data.a Y ≤ F.pointOrbitRank (origin.slot B (d+2) i.succ z) := by
      obtain ⟨t, ht, et⟩ := ((F.pullback q).domain_isGreatest A).1
      have hy : F.data.a Y = R.pointOrbitRank t :=
        ((F.pullback_ranks q B.smooth A).2.symm.trans et.symm).trans (hh t (hA.1 ht).2).symm
      rw [hy]
      exact ((R.domain_isGreatest T).2 ⟨t, (hA.1 ht).1, rfl⟩).trans_eq (he.symm.trans (hh z (hu z hz)))
    refine ⟨Y, ?_, closure_minimal ?_ (Y.isClosed.preimage (origin.slot_regular B (d+1) i).continuous)⟩
    · by_contra! hdim
      exact hn ⟨i, Y, fun t ht => subset_closure ⟨t, hl ht, rfl⟩, by omega, z, hz, hr'⟩
    rintro _ ⟨x, hx, rfl⟩
    exact subset_closure ⟨x, hx, rfl⟩
  have hi := p.sdim_imageClosure_eq_of_injOn A (fun t ht v hv h =>
    ProjectiveModel.Product.ext h ((hA.1 ht).2.trans (hA.1 hv).2.symm))
  have hA' := dimension_power_le (d+1) (p.imageClosure A) _ hproj
  have hT := f.fiber_dim hA
  have hE := (sdim_strictMono B.smooth.1).monotone (le_whole (f.imageClosure T))
  rw [hi, Nat.cast_add, Nat.cast_one] at hA'
  linarith only [hA', hT, hE, hd]

private theorem tuple_coordinates (k : ℕ) (u : B.X) (x : Fin k → B.X) :
    ∃ z : (origin.power B (k+1)).X, z.snd = u ∧
      (fun i => origin.slot B (k+1) i z) = Fin.cons u x := by
  let v := B.powerMap origin B (fun _ => Classical.arbitrary origin.X) (fun i _ => x i) u
  refine ⟨⟨v, u⟩, rfl, funext fun i => Fin.cases rfl (fun j => ?_) i⟩
  exact B.slot_powerMap origin B _ _ j u

private theorem ManySection.above (hs : ManySection (B := B) W d C)
    {Z : Subvariety (origin.power B (d+2)).X}
    (hZ : ∀ z ∈ (Z : Set (origin.power B (d+2)).X), ∀ i, origin.slot B (d+2) i z ∈ (C : Set B.X))
    (hi : ∃ z ∈ (Z : Set (origin.power B (d+2)).X), Function.Injective (fun i => origin.slot B (d+2) i z)) :
    ∃ T, Z ≤ T ∧ (origin.joint B W (d+2)).V.data.a Z = (origin.joint B W (d+2)).V.data.a T ∧
      ((d : ℤ)+2)*(sdim E-d) + sdim Z ≤ sdim T := by
  let J := (origin.joint B W (d+2)).V
  obtain ⟨T, hT, hle, he⟩ := J.exists_special_above (origin.power B (d+2)).smooth.1 Z
  exact ⟨T, hle, J.domain_eq_smooth (origin.power B (d+2)).smooth hle he.symm,
    (le_sub_iff_add_le).mp (hs T hT Z hle hZ hi)⟩

/-- For point tests it suffices to control the dimension of a single
joint rank locus through each tuple of distinct points. -/
def PointSection (W : WeightedVariation B.M w) (d : ℕ) (C : Subvariety B.X) : Prop :=
  ∀ z : (origin.power B (d+2)).X, (∀ i, origin.slot B (d+2) i z ∈ (C : Set B.X)) →
    Function.Injective (fun i => origin.slot B (d+2) i z) →
    ∃ T : Subvariety (origin.power B (d+2)).X, z ∈ (T : Set (origin.power B (d+2)).X) ∧
      (origin.joint B W (d+2)).V.pointOrbitRank z = (origin.joint B W (d+2)).V.data.a T ∧
      ((d : ℤ)+2)*(sdim E-d) ≤ sdim T

theorem ManySection.points (hs : ManySection (B := B) W d C) : PointSection (B := B) W d C := by
  intro z hz hi
  obtain ⟨T, hle, hr, hd⟩ := hs.above (Z := point z) (by rintro _ rfl; exact hz) ⟨z, rfl, hi⟩
  rw [Variation.domain_point] at hr
  rw [(origin.power B (d+2)).point_dim, add_zero] at hd
  exact ⟨T, hle rfl, hr, hd⟩

theorem PointSection.projection (hs : PointSection (B := B) W d C) (hu : u ∈ (C : Set B.X))
    (x : Fin (d+1) → B.X) (hx : ∀ i, x i ∈ (C : Set B.X)) (hne : ∀ i, x i ≠ u)
    (hi : Function.Injective x) :
    ∃ (i : Fin (d+1)) (Z : Subvariety B.X), x i ∈ (Z : Set B.X) ∧ sdim E - d ≤ sdim Z ∧
      (W.V.frozenPair u).data.a Z ≤ (W.V.frozenPair u).pointOrbitRank (x i) := by
  obtain ⟨z, hz, he⟩ := tuple_coordinates (d+1) u x
  have he' (i : Fin (d+1)) : origin.slot B (d+2) i.succ z = x i := congrFun he i.succ
  have hj : Function.Injective (fun i => origin.slot B (d+2) i z) := by
    rw [he]
    exact Fin.cons_injective_iff.mpr ⟨by rintro ⟨i, h⟩; exact hne i h, hi⟩
  have hc : ∀ i, origin.slot B (d+2) i z ∈ (C : Set B.X) := by
    intro i
    rw [congrFun he i]
    exact Fin.cases hu hx i
  obtain ⟨T, hT, hr, hd⟩ := hs z hc hj
  obtain ⟨i, Y, hy, hd', t, ht, h⟩ := tuple_projection (W := W) (Z := point z) (b := 0)
    (singleton_subset_iff.mpr hT) (by rwa [Variation.domain_point])
    (by rintro _ rfl; exact hz) (by simpa using hd)
  change t = z at ht
  rw [ht, he'] at h
  exact ⟨i, Y, (he' i) ▸ hy z rfl, by simpa using hd', h⟩

theorem ManySection.projection (hs : ManySection (B := B) W d C) (hu : u ∈ (C : Set B.X))
    (x : Fin (d+1) → B.X) (hx : ∀ i, x i ∈ (C : Set B.X)) (hne : ∀ i, x i ≠ u)
    (hi : Function.Injective x) :
    ∃ (i : Fin (d+1)) (Z : Subvariety B.X), x i ∈ (Z : Set B.X) ∧ sdim E - d ≤ sdim Z ∧
      (W.V.frozenPair u).data.a Z ≤ (W.V.frozenPair u).pointOrbitRank (x i) :=
  hs.points.projection hu x hx hne hi

private theorem size_of_no_tuple {X : Type*} {S : Set X} {k : ℕ}
    (h : ¬∃ x : Fin k → X, Function.Injective x ∧ ∀ i, x i ∈ S) : S.Finite ∧ S.ncard < k := by
  induction k with
  | zero => exact (h ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩).elim
  | succ k ih =>
    by_cases he : ∃ x : Fin k → X, Function.Injective x ∧ ∀ i, x i ∈ S
    · obtain ⟨x, hi, hx⟩ := he
      have hs : S ⊆ range x := by
        intro y hy
        by_contra hn
        exact h ⟨Fin.cons y x, Fin.cons_injective_iff.mpr ⟨hn, hi⟩, fun i => Fin.cases hy hx i⟩
      have hfin := finite_range x
      have ht := ncard_le_ncard hs hfin
      rw [ncard_range_of_injective hi, Nat.card_fin] at ht
      exact ⟨hfin.subset hs, Nat.lt_succ_of_le ht⟩
    exact ⟨(ih he).1, (ih he).2.trans (Nat.lt_succ_self _)⟩

private theorem MovingBound.lower (hm : MovingBound (B := B) W d) (u : B.X) {Y : Subvariety B.X}
    (hd : sdim E - d ≤ sdim Y) :
    (W.V.frozenPair u).data.a E - sdim E + sdim Y ≤ (W.V.frozenPair u).data.a Y := by
  have hr := hm Y hd
  have hl := Variation.frozenPair_lower W.V u Y
  rw [Variation.moving_rank_whole (B := B) W.V u] at hr
  rw [W.V.frozenPair_moving_rank (B := B) u]
  omega

/-- At most d off-anchor fibers can lose d+1 or more orbit dimensions. -/
theorem PointSection.off_anchor (hs : PointSection (B := B) W d C) (hm : MovingBound (B := B) W d)
    (hu : u ∈ (C : Set B.X)) :
    let S := {x ∈ (C : Set B.X) | x ≠ u ∧ (W.V.frozenPair u).pointOrbitRank x < (W.V.frozenPair u).data.a E - d}
    S.Finite ∧ S.ncard ≤ d := by
  intro S
  have h : ¬∃ x : Fin (d+1) → B.X, Function.Injective x ∧ ∀ i, x i ∈ S := by
    rintro ⟨x, hi, hx⟩
    obtain ⟨i, Z, _, hd, hz⟩ := hs.projection hu x (fun i => (hx i).1) (fun i => (hx i).2.1) hi
    have hr := hm.lower u hd
    have he := (hx i).2.2
    omega
  obtain ⟨hf, ht⟩ := size_of_no_tuple h
  exact ⟨hf, Nat.le_of_lt_succ ht⟩

private theorem distinct_points {Y : Subvariety B.X} (h : 0 < sdim Y) (u : B.X) (k : ℕ) :
    ∃ x : Fin k → B.X, Function.Injective x ∧ ∀ i, x i ∈ (Y : Set B.X) ∧ x i ≠ u := by
  letI := B.M.t1
  by_contra hn
  let S := {x ∈ (Y : Set B.X) | x ≠ u}
  have hS : S.Finite := (size_of_no_tuple (S := S) hn).1
  have hf : (Y : Set B.X).Finite := (hS.insert u).subset (fun x hx =>
    (em (x = u)).imp_right (fun he => ⟨hx, he⟩))
  have hs : (Y : Set B.X).Subsingleton := by
    by_contra ht
    exact Y.isIrreducible.isConnected.isPreconnected.infinite_of_nontrivial (not_subsingleton_iff.mp ht) hf
  obtain ⟨x, hx⟩ := Y.isIrreducible.nonempty
  have he : Y = point x := le_antisymm (fun _ hy => hs hy hx) (singleton_subset_iff.mpr hx)
  rw [he, B.point_dim] at h
  exact lt_irrefl _ h

/-- A positive-dimensional member admits an ambient enlargement of
the same frozen rank and codimension at most d minus its dimension. -/
theorem ManySection.enlarge (hs : ManySection (B := B) W d C) (hu : u ∈ (C : Set B.X))
    {Y : Subvariety B.X} (hY : Y ≤ C) (hd : 0 < sdim Y) :
    ∃ X : Subvariety B.X, Y ≤ X ∧ sdim E - d + sdim Y ≤ sdim X ∧
      (W.V.frozenPair u).data.a X = (W.V.frozenPair u).data.a Y := by
  let D := origin.power B (d+1)
  let L := origin.power B (d+2)
  let P : Subvariety L.X := D.M.productVariety B.M (PointExcess.power Y (d+1)) (point u)
  have hp (z : L.X) : z ∈ (P : Set L.X) ↔
      (∀ i : Fin (d+1), origin.slot B (d+2) i.succ z ∈ (Y : Set B.X)) ∧ z.snd = u := by
    change z.fst ∈ (PointExcess.power Y (d+1) : Set D.X) ∧ z.snd = u ↔ _
    exact and_congr (OwnEnvelope.mem_power Y (d+1) z.fst) Iff.rfl
  have hdim : sdim P = ((d : ℤ)+1) * sdim Y := by
    refine (D.M.sdim_productVariety B.M _ _).trans ?_
    rw [B.point_dim, add_zero, OwnEnvelope.sdim_power, Nat.cast_add, Nat.cast_one]
  have hdist : ∃ z ∈ (P : Set L.X), Function.Injective (fun i => origin.slot B (d+2) i z) := by
    obtain ⟨x, hi, hx⟩ := distinct_points hd u (d+1)
    obtain ⟨z, hz, he⟩ := tuple_coordinates (d+1) u x
    refine ⟨z, (hp z).mpr ⟨fun i => ?_, hz⟩, ?_⟩
    · rw [congrFun he i.succ]
      exact (hx i).1
    rw [he]
    exact Fin.cons_injective_iff.mpr ⟨by rintro ⟨i, e⟩; exact (hx i).2 e, hi⟩
  have hm (z : L.X) (hz : z ∈ (P : Set L.X)) (i : Fin (d+2)) : origin.slot B (d+2) i z ∈ (C : Set B.X) := by
    obtain ⟨ht, hu'⟩ := (hp z).mp hz
    exact Fin.cases (show z.snd ∈ (C : Set B.X) from hu'.symm ▸ hu) (fun j => hY (ht j)) i
  obtain ⟨T, hle, ha, ht⟩ := hs.above hm hdist
  rw [hdim] at ht
  obtain ⟨i, X, hi, hX, z, hz, he⟩ := tuple_projection hle ha (fun v hv => ((hp v).mp hv).2) ht
  have hYX : Y ≤ X := by
    intro t h
    obtain ⟨v, hv, hev⟩ := tuple_coordinates (d+1) u (fun _ => t)
    have hv' (j : Fin (d+1)) : origin.slot B (d+2) j.succ v = t := congrFun hev j.succ
    have hv'' : v ∈ (P : Set L.X) := (hp v).mpr ⟨fun j => (hv' j).symm ▸ h, hv⟩
    exact hv' i ▸ hi v hv''
  let V := W.V.frozenPair u
  exact ⟨X, hYX, hX, le_antisymm (he.trans ((V.domain_isGreatest Y).2
    ⟨_, ((hp z).mp hz).1 i, rfl⟩)) (V.domain_mono hYX)⟩

/-- For a positive-dimensional member one can choose the anchor on
a smooth open piece. This also preserves the moving orbit dimension. -/
theorem ManySection.enlarge_moving (hs : ManySection (B := B) W d C)
    {Y : Subvariety B.X} (hY : Y ≤ C) (hd : 0 < sdim Y) :
    ∃ X : Subvariety B.X, Y ≤ X ∧ sdim E - d + sdim Y ≤ sdim X ∧
      W.V.restrictedMonodromyRank X = W.V.restrictedMonodromyRank Y := by
  let P := AnchorSpread.piece B Y
  let x := Classical.arbitrary P.B.X
  let u := P.val x
  have hu : u ∈ (Y : Set B.X) := by
    rw [←P.image_of_whole]
    exact subset_closure ⟨x, mem_univ _, rfl⟩
  obtain ⟨X, hl, hdim, ha⟩ := hs.enlarge (hY hu) hY hd
  refine ⟨X, hl, hdim, ?_⟩
  have he : (W.V.frozenPair u).data.a Y = W.V.pointOrbitRank u + W.V.restrictedMonodromyRank Y := by
    have hh := ((W.V.frozenPair u).pullback_ranks P.regular B.smooth (whole P.B.X)).2
    rw [P.image_of_whole] at hh
    exact hh.symm.trans ((W.V.pullback P.regular).frozenPair_moving_rank (B := P.B) x)
  have hr := Variation.frozenPair_lower W.V u X
  have ht := W.V.stationary_rank_antitone hl
  dsimp only at ht
  have hmono := W.V.domain_mono hl
  omega

/-- Both ambient orbit dimensions are realized on a section of the
expected positive dimension, without any moving rank hypothesis. -/
theorem ManySection.generic (hs : ManySection (B := B) W d C) (hd : sdim C = (d : ℤ)) (hp : 0 < d) :
    W.V.data.a C = W.V.data.a E ∧ W.V.restrictedMonodromyRank C = W.V.restrictedMonodromyRank E := by
  obtain ⟨X, _, hx, hr⟩ := hs.enlarge_moving le_rfl (by omega)
  have he : X = E := (le_whole X).eq_or_lt.resolve_right (fun hl => by
    have := sdim_strictMono B.smooth.1 hl; omega)
  rw [he] at hr
  have ht := W.V.stationary_rank_antitone (le_whole C)
  dsimp only at ht
  have hmono := W.V.domain_mono (le_whole C)
  omega

open RankSections

/-- Every proper drop for the frozen comparison is a point. The bound
counts the anchor itself as a possible further drop. -/
theorem ManySection.frozen (hs : ManySection (B := B) W d C) (hd : sdim C = (d : ℤ))
    (hm : MovingBound (B := B) W d) (hu : u ∈ (C : Set B.X)) :
    ∃ F : Set B.X, F.Finite ∧ F.ncard ≤ d+1 ∧ excessive (W.V.frozenPair u) C ⊆ point '' F := by
  let V := W.V.frozenPair u
  let S := {x ∈ (C : Set B.X) | x ≠ u ∧ V.pointOrbitRank x < V.data.a E - d}
  obtain ⟨hfin, hcard⟩ : S.Finite ∧ S.ncard ≤ d := hs.points.off_anchor hm hu
  refine ⟨insert u S, hfin.insert u, (ncard_insert_le u S).trans (Nat.add_le_add_right hcard 1), ?_⟩
  rintro Y ⟨hY, hr⟩
  rw [Variation.source_defect_sdim, Variation.source_defect_sdim, hd] at hr
  have hc := (W.V.frozenPair u).domain_mono (le_whole C)
  obtain ⟨x, hx⟩ := Y.isIrreducible.nonempty
  have he : point x = Y := by
    by_contra hn
    have hh := sdim_strictMono B.smooth.1 (lt_of_le_of_ne (singleton_subset_iff.mpr hx) hn)
    rw [B.point_dim] at hh
    obtain ⟨X, _, hdim, ha⟩ := hs.enlarge hu hY hh
    have hl := hm.lower u (Y := X) (by omega)
    omega
  rw [←he, Variation.domain_point, B.point_dim, sub_zero] at hr
  refine ⟨x, ?_, he⟩
  by_cases hu' : x = u
  · exact .inl hu'
  exact .inr ⟨hY hx, hu', hr.trans_le (sub_le_sub_right hc _)⟩

/-- All strict source-defect drops remain isolated and finite after
adjoining any stationary summand. Its choice can change the finite set. -/
theorem ManySection.stationary (hs : ManySection (B := B) W d C) (hd : sdim C = (d : ℤ))
    (hm : MovingBound (B := B) W d) (A : WeightedVariation B.M w) (hA : A.V.data.p E = 0) :
    ∃ F : Set B.X, F.Finite ∧ excessive (W.plus A).V C ⊆ point '' F := by
  obtain ⟨U, hu, hU, he⟩ := exists_finite_samples W A hA (C : Set B.X)
  letI := hU.to_subtype
  choose F hF _ hf using fun u : U => hs.frozen hd hm (hu u.property)
  refine ⟨⋃ u, F u, finite_iUnion hF, ?_⟩
  rintro Y ⟨hY, hr⟩
  have hlt : Y < C := lt_of_le_of_ne hY (ne_of_apply_ne _ hr.ne)
  have ho : Y ∈ optima (W.plus A).V.data.e {Y, C} := by
    refine ⟨.inl rfl, ?_⟩
    rintro T (rfl | rfl) ht
    · exact (lt_irrefl _ ht).elim
    exact hr
  obtain ⟨x, hx⟩ := Y.isIrreducible.nonempty
  obtain ⟨u, hu', ho'⟩ := he _ Y ho ⟨x, hx, hY hx⟩
  obtain ⟨y, hy, ey⟩ := hf ⟨u, hu'⟩ ⟨hY, ho'.2 C (.inr rfl) hlt⟩
  exact ⟨y, mem_iUnion_of_mem _ hy, ey⟩

theorem ManySection.finite (hs : ManySection (B := B) W d C) (hd : sdim C = (d : ℤ))
    (hm : MovingBound (B := B) W d) (A : WeightedVariation B.M w) (hA : A.V.data.p E = 0) :
    (optima (W.plus A).V.data.e (inside (C : Set B.X))).Finite := by
  obtain ⟨F, hF, he⟩ := hs.stationary hd hm A hA
  refine ((hF.image point).insert C).subset fun Y hY => ?_
  rcases (show Y ≤ C from hY.1).eq_or_lt with h | h
  · exact .inl h
  exact .inr (he ⟨h.le, hY.2 C Subset.rfl h⟩)

end
end ZilberPink.Coordinates.FrozenOne
