import ZilberPink.PairGainSequence
import ZilberPink.MovingPeriods.JointRanks
import ZilberPink.MovingPeriods.Powers

/-!
# Dense sets of mutually optimal points

After partitioning by the restriction ideal in the stationary fiber
one part is still Zariski dense.
Any point of that part can supply the frozen fiber for all the others.
-/

namespace ZilberPink.Coordinates.DensePartner
open Set RankSections WeightedVariation ModelObj
noncomputable section

variable {B : ModelObj} {w : ℤ} (W C : WeightedVariation B.M w)
local notation "E" => whole B.X

theorem mutual_general (hc : C.V.data.p E = 0) (hd : Dense (optimalPoints (W.plus C).V E)) :
    ∃ P : Set B.X, Dense P ∧ P ⊆ optimalPoints (W.plus C).V E ∧ ∀ x ∈ P, ∀ y ∈ P,
      x ∈ optimalPoints (W.V.frozenPair y) E := by
  let z := Classical.arbitrary B.X
  have h : (E : Set B.X) ⊆ closure (optimalPoints (W.plus C).V E) := fun x _ => hd x
  obtain ⟨P, hP, hp, he⟩ := JointGrowth.dense_same_value h _ (FrozenOne.kernel_finite C W z)
  exact ⟨P, fun x => hp (mem_univ x), hP,
    fun x hx y hy => FrozenOne.optimal C W z hc (he y hy x hx).le rfl (hP hx)⟩

theorem dense_sdiff {P F : Set B.X} (h : Dense P) (hf : IsClosed F) (hn : F ≠ univ) :
    Dense (P \ F) := by
  intro x
  refine mem_closure_iff.mpr fun U hu hx => ?_
  obtain ⟨a, ha⟩ := nonempty_compl.mpr hn
  obtain ⟨y, _, hy⟩ := (whole B.X).isIrreducible.2 U Fᶜ hu hf.isOpen_compl
    ⟨x, mem_univ x, hx⟩ ⟨a, mem_univ a, ha⟩
  obtain ⟨z, ⟨hz, hz'⟩, hp⟩ := mem_closure_iff.mp (h y) _ (hu.inter hf.isOpen_compl) hy
  exact ⟨z, hz, hp, hz'⟩

theorem dense_slots_sdiff (D B : ModelObj) {P : Set B.X} (hd : Dense P) (n : ℕ)
    {F : Set (D.power B n).X} (hf : IsClosed F) (hn : F ≠ univ) :
    Dense ({x : (D.power B n).X | ∀ j, D.slot B n j x ∈ P} \ F) :=
  dense_sdiff (B := D.power B n) (D.dense_slots B hd n) hf hn

end
end ZilberPink.Coordinates.DensePartner

/-!
## Weak defect estimates on a power

On a member of full orbit dimension the weak defects of the projected
closures give an additive lower bound. On an enlargement of a
tuple without a strict increase of source defect, losses
relative to contracted systems give an upper bound.
-/

namespace ZilberPink.Coordinates.FrozenPower

open Set ModelObj WeightedVariation HorizontalDimension
noncomputable section

variable {B : ModelObj} {w : ℤ} (W C : WeightedVariation B.M w) {k : ℕ}
local notation "D" => origin.power B k
local notation "J" => WeightedVariation.V (origin.joint B W k)
local notation "Reg" => origin.slot_regular B k
local notation "Slot" => origin.slot B k
variable {Y : Subvariety (origin.power B k).X}

theorem generic_lower (hw : W.V.OrbitFromMonodromy) (ha : (J).data.a Y = (J).data.a (whole (D).X)) :
    ∑ i, weakDefect W.V ((Reg i).imageClosure Y) ≤ weakDefect (B := D) (J) Y := by
  have hm := stationary_power W Y
  have hd := JointMoving.sum_dimension B k Y
  simp only [generic_slot W Y ha, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hm
  rw [ha, JointMoving.ambient origin B W hw k] at hm
  simp only [weakDefect, Finset.sum_sub_distrib]
  omega

theorem flat_upper (hc : C.V.data.p (whole B.X) = 0) (hk : C.V.data.a (whole B.X) < (k : ℤ))
    {q : (origin.power B k).X} (hq : q ∈ (Y : Set (D).X)) (hy : (J).data.e Y ≤ (J).data.e (point q))
    (T : Fin k → WeightedVariation B.M w) (b : Fin k → ℤ)
    (ht : ∀ i, W.V.LocalHodgeRepresentation (T i).V)
    (hp : ∀ i, (T i).V.data.p ((Reg i).imageClosure Y) = 0)
    (hb : ∀ i, (C.plus W).V.pointOrbitRank (Slot i q) - (C.plus (T i)).V.pointOrbitRank (Slot i q) < b i) :
    weakDefect (B := D) (J) Y < ∑ i, b i := by
  have hr := PowerRank.joint_le_sum C W T hc ht q (b := fun i => b i - 1) (by
    intro i
    have h := hb i
    change _ ≤ _ + (b i - 1)
    omega)
  have hm := flat_power W Y T ht hp hq
  change (PowerRank.mixed T).V.pointOrbitRank q + _ ≤ _ at hm
  rw [Variation.source_defect_sdim, Variation.source_defect_point] at hy
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hr
  unfold weakDefect
  omega

/-- A fixed choice of positive period tests in each slot provides
a lower bound away from a proper closed set. -/
theorem generic_bound (hw : W.V.OrbitFromMonodromy) (G : Set B.X) (ho : IsOpen G) (hn : G.Nonempty)
    (L : Fin k → List (WeightedVariation B.M w)) (b : Fin k → ℤ)
    (hg : ∀ (Z : Subvariety B.X), ((Z : Set B.X) ∩ G).Nonempty → W.V.data.a Z = W.V.data.a (whole B.X) →
      ∀ i, (∀ U ∈ L i, 0 < U.V.data.p Z) → b i ≤ W.V.restrictedMonodromyRank Z - sdim Z) :
    ∃ F : Set (D).X, IsClosed F ∧ F ≠ univ ∧ ∀ Y : Subvariety (D).X,
      (∀ i U, U ∈ L i → 0 < U.V.data.p ((Reg i).imageClosure Y)) →
      weakDefect (B := D) (J) Y < ∑ i, b i → (Y : Set (D).X) ⊆ F := by
  let I := Σ i, Fin (L i).length
  let R := fun i : I => ((L i.1).get i.2).V.pullback (Reg i.1)
  let O := ⋂ i : Fin k, Slot i ⁻¹' G
  have hO : IsOpen O := isOpen_iInter_of_finite fun i => ho.preimage (Reg i).continuous
  have hne : ((whole (D).X : Set (D).X) ∩ O).Nonempty := by
    obtain ⟨u, hu⟩ := hn
    exact ⟨OwnEnvelope.diagonal B k u, mem_univ _, mem_iInter.mpr fun i =>
      (show Slot i (OwnEnvelope.diagonal B k u) ∈ G by rwa [OwnEnvelope.slot_diagonal])⟩
  let A := {Y : Subvariety (D).X | Y ≤ whole (D).X ∧ (∀ i, 0 < (R i).data.p Y) ∧
    weakDefect (B := D) (J) Y < ∑ i, b i}
  have hh : closure (locus A) ≠ univ := by
    intro he
    obtain ⟨Y, _, ⟨q, hq, hu⟩, ha, hp, hd⟩ := weak_density (B := D) (J) R (∑ i, b i) hO hne he.ge
    have hl (i : Fin k) : b i ≤ weakDefect W.V ((Reg i).imageClosure Y) := by
      refine hg _ ⟨Slot i q, subset_closure (mem_image_of_mem _ hq), mem_iInter.mp hu i⟩
        (generic_slot W Y ha i) i (fun U hU => ?_)
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hU
      rw [← ((L i).get j).V.pullback_period (Reg i) B.smooth Y]
      exact hp ⟨i, j⟩
    exact hd.not_ge ((Finset.sum_le_sum fun i _ => hl i).trans (generic_lower W hw ha))
  refine ⟨_, isClosed_closure, hh, fun Y hp hd q hq => subset_closure (mem_iUnion₂.mpr ⟨Y, ?_, hq⟩)⟩
  refine ⟨le_whole _, fun i => ?_, hd⟩
  change 0 < (((L i.1).get i.2).V.pullback (Reg i.1)).data.p Y
  rw [Variation.pullback_period _ _ B.smooth]
  exact hp i.1 _ ((L i.1).get_mem i.2)

end
end ZilberPink.Coordinates.FrozenPower

/-!
## Bounding the length of the power by the source dimension

Use the first slot of a tuple as the frozen fiber. Its own rank
difference is unconditioned. In every other slot the rank difference
can be taken after adjoining the first fiber.
-/

namespace ZilberPink.Coordinates.FrozenPower
open Set ModelObj WeightedVariation HorizontalDimension
noncomputable section

variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w) {n : ℕ}
local notation "D" => origin.power B (n+1)
local notation "J" => WeightedVariation.V (origin.joint B W (n+1))
local notation "Reg" => origin.slot_regular B (n+1)
local notation "Slot" => origin.slot B (n+1)

theorem joint_head_le (T : Fin (n+1) → WeightedVariation B.M w)
    (ht : ∀ i, W.V.LocalHodgeRepresentation (T i).V) (q : (origin.power B (n+1)).X) :
    (J).pointOrbitRank q - (PowerRank.mixed T).V.pointOrbitRank q ≤
      W.V.pointOrbitRank (Slot 0 q) - (T 0).V.pointOrbitRank (Slot 0 q) +
      ∑ i : Fin n, (((W.freeze (Slot 0 q)).plus W).V.pointOrbitRank (Slot i.succ q) -
        ((W.freeze (Slot 0 q)).plus (T i.succ)).V.pointOrbitRank (Slot i.succ q)) := by
  rw [←PowerRank.mixed_const W]
  exact PowerRank.head_sum_le (B := D) (fun i => pullback (Reg i) W)
    (fun i => pullback (Reg i) (T i)) (fun i => (ht i).pullback (Reg i)) q

/-- Each strict tail estimate saves one. More tail slots than the
base dimension suffice, regardless of the rank of the first fiber. -/
theorem flat_upper_dimension {Y : Subvariety (origin.power B (n+1)).X}
    (hk : sdim (whole B.X) < (n : ℤ)) {q : (origin.power B (n+1)).X}
    (hq : q ∈ (Y : Set (D).X)) (hy : (J).data.e Y ≤ (J).data.e (point q))
    (T : Fin (n+1) → WeightedVariation B.M w) (b : Fin (n+1) → ℤ)
    (ht : ∀ i, W.V.LocalHodgeRepresentation (T i).V)
    (hp : ∀ i, (T i).V.data.p ((Reg i).imageClosure Y) = 0)
    (h₀ : W.V.pointOrbitRank (Slot 0 q) - (T 0).V.pointOrbitRank (Slot 0 q) ≤ b 0 + sdim (whole B.X))
    (hb : ∀ i : Fin n, ((W.freeze (Slot 0 q)).plus W).V.pointOrbitRank (Slot i.succ q) -
      ((W.freeze (Slot 0 q)).plus (T i.succ)).V.pointOrbitRank (Slot i.succ q) < b i.succ) :
    weakDefect (B := D) (J) Y < ∑ i, b i := by
  have hr : (J).pointOrbitRank q - (PowerRank.mixed T).V.pointOrbitRank q ≤
      b 0 + sdim (whole B.X) + ∑ i : Fin n, (b i.succ - 1) :=
    (joint_head_le W T ht q).trans (add_le_add h₀ (Finset.sum_le_sum fun i _ => by have := hb i; omega))
  have hm := flat_power W Y T ht hp hq
  change (PowerRank.mixed T).V.pointOrbitRank q + _ ≤ _ at hm
  rw [Variation.source_defect_sdim, Variation.source_defect_point] at hy
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hr
  rw [Fin.sum_univ_succ]
  unfold weakDefect
  omega

end
end ZilberPink.Coordinates.FrozenPower

namespace ZilberPink.Coordinates.FrozenPower

open Set WeightedVariation HorizontalDimension RankSections
noncomputable section
variable {B : ModelObj}
local notation "E" => whole B.X
local notation "M" => WeightedVariation B.M 0

set_option autoImplicit false
open private WeightedVariation.stationary_add_moving from ZilberPink.Geometric.PeriodZero

/-- Test optimality on a fiber of the inactive system through x.
Its dimension gives a lower bound on the necessary rank loss. -/
theorem individual_gain (C W T : WeightedVariation B.M 0) (z : B.X) (hc : C.V.data.p E = 0)
    (hr : W.V.LocalHodgeRepresentation T.V)
    (hd : T.V.data.p E < sdim E) (x : B.X) (hx : x ∈ RankSections.optimalPoints (B := B) (C.plus W).V E) :
    (C.plus W).V.pointOrbitRank x - (C.plus T).V.pointOrbitRank x <
      (W.V.data.a E - T.V.monodromyOrbitRank z) - (sdim E - T.V.data.p E) := by
  let L := C.plus W
  let K := C.plus T
  have hK : L.V.LocalHodgeRepresentation K.V :=
    representation_plus (U := C) (W := W) (.refl _) hr
  obtain ⟨Y, hY, _, hp, hb⟩ := T.V.exists_large_flat_extension (le_whole (point x)) (T.V.period_point x)
  have hl : point x < Y := lt_of_le_of_ne hY
    (ne_of_apply_ne sdim (by rw [B.point_dim]; omega))
  have h₁ := hx.2 Y (le_whole Y) hl
  change L.V.data.e (point x) < L.V.data.e Y at h₁
  rw [Variation.source_defect_sdim, Variation.source_defect_sdim, B.point_dim, L.V.domain_point] at h₁
  have hz : K.V.data.p Y = 0 := (congrFun (ShortPower.period_fixed_plus T C hc) Y).trans hp
  have he := K.V.domain_eq_smooth B.smooth hY (K.V.group_eq_of_period_zero_smooth B.smooth hz hY)
  rw [K.V.domain_point] at he
  have h₂ := hK.increment B.smooth (le_whole Y)
  have h₃ : L.V.data.a E ≤ C.V.data.a E + W.V.data.a E :=
    C.V.directSum_domain_le W.V (C.weight.trans W.weight.symm) E
  have h₄ : C.V.data.a E + T.V.monodromyOrbitRank z ≤ K.V.data.a E :=
    WeightedVariation.stationary_add_moving C T z hc
  change L.V.pointOrbitRank x - K.V.pointOrbitRank x < _
  omega

end
end ZilberPink.Coordinates.FrozenPower

namespace ZilberPink.Coordinates.FrozenPower

open Set WeightedVariation HorizontalDimension RankSections
noncomputable section
variable {B : ModelObj}
local notation "E" => whole B.X
local notation "M" => WeightedVariation B.M 0

open private HorizontalDimension.flat_sum from ZilberPink.Geometric.Families

/-- A finite list of partitions works for every member meeting one
open subset. For each partition, the same threshold bounds a gain
at a frozen optimum from above and a moving defect at a generic
member from below. -/
theorem patterns (W : M) (z : B.X) (hw : W.V.OrbitFromMonodromy)
    (hn : NeatLevel (W.V.monodromyGroup z)) :
    ∃ (I : Type) (_ : Fintype I) (T : I → M) (b : I → ℤ) (L : I → List M)
      (G : Set B.X), IsOpen G ∧ G.Nonempty ∧
      (∀ i, W.V.LocalHodgeRepresentation (T i).V) ∧
      (∀ i x, W.V.pointOrbitRank x - (T i).V.pointOrbitRank x ≤ b i + sdim E) ∧
      (∀ Y : Subvariety B.X, ((Y : Set B.X) ∩ G).Nonempty → 0 < sdim Y →
        ∃ i, (∀ U ∈ L i, 0 < U.V.data.p Y) ∧ (T i).V.data.p Y = 0 ∧
          ∀ C : M, C.V.data.p E = 0 → ∀ x ∈ (Y : Set B.X) ∩ G, x ∈ RankSections.optimalPoints (B := B) (C.plus W).V E →
            (C.plus W).V.pointOrbitRank x - (C.plus (T i)).V.pointOrbitRank x < b i) ∧
      (∀ Y : Subvariety B.X, ((Y : Set B.X) ∩ G).Nonempty →
        W.V.data.a Y = W.V.data.a E → ∀ i, (∀ U ∈ L i, 0 < U.V.data.p Y) →
          b i ≤ W.V.restrictedMonodromyRank Y - sdim Y) := by
  classical
  obtain ⟨S, hS, hV, hm, h⟩ := W.V.exists_period_splitting (B := B) hn
  let I := ↥(S.toFinset.powerset)
  let L := fun i : I => S.filter fun u => decide (u ∈ i.val)
  let R := fun i : I => S.filter fun u => !decide (u ∈ i.val)
  let T := fun i => sum (R i)
  let b := fun i => (sum (L i)).V.data.a E - (sdim E - (T i).V.data.p E)
  have perm (i) : ((L i) ++ (R i)).Perm S := List.filter_append_perm _ _
  have hT (i) : W.V.LocalHodgeRepresentation (T i).V :=
    hV.trans (representation_sum _ fun _ hu => (quotient_of_mem (List.mem_filter.mp hu).1).representation)
  have rank (i) : W.V.data.a E - (T i).V.monodromyOrbitRank z ≤ (sum (L i)).V.data.a E := by
    have hg : (sum (L i ++ R i)).V.LocalHodgeRepresentation (sum S).V :=
      representation_sum _ fun _ hu => (quotient_of_mem ((perm i).mem_iff.mpr hu)).representation
    have full : (T i).V.restrictedMonodromyRank E = (T i).V.data.a E := by
      apply Variation.sum_orbit_of_full
      intro U hU
      have h' := hS _ (List.mem_filter.mp hU).1
      exact (U.V.restricted_rank_of_simple h'.simple rfl h'.positive).trans
        (h'.full.orbitFromMonodromy.at_point z)
    apply sub_le_iff_le_add.mpr
    rw [← hw.at_point z, hm]
    refine (hg.orbit_le E).trans ?_
    rw [sum_append]
    exact ((sum (L i)).V.directSum_domain_le (T i).V ((sum (L i)).weight.trans (T i).weight.symm) E).trans
      (add_le_add_right (full.ge.trans ((T i).V.restrictedMonodromyRank_le E z)) _)
  choose O ho hne hf using fun i : I => (T i).V.exists_relative_open_fiber_bound E
  have hne' : (⋂ i, O i).Nonempty := by
    by_contra he
    have hu : (⋃ i, (O i)ᶜ) = univ := by rw [←compl_iInter, not_nonempty_iff_eq_empty.mp he, compl_empty]
    obtain ⟨i, hi⟩ := dense_select (B := B) (S := fun i => (O i)ᶜ) (by rw [hu]; exact dense_univ)
    obtain ⟨x, _, hx⟩ := hne i
    exact (closure_minimal Subset.rfl (ho i).isClosed_compl (hi x)) hx
  refine ⟨I, inferInstance, T, b, L, ⋂ i, O i, isOpen_iInter_of_finite ho, hne', hT, ?_, ?_, ?_⟩
  · intro i x
    have hi := (hT i).increment B.smooth (le_whole (point x))
    rw [W.V.domain_point, (T i).V.domain_point] at hi
    have ht := rank i
    have h₁ := ((T i).V.restrictedMonodromyRank_bounds E).2
    rw [(T i).V.moving_rank_whole z] at h₁
    have h₂ : 0 ≤ (T i).V.data.p E := Int.natCast_nonneg _
    unfold b
    omega
  · rintro Y ⟨x, hx, hg⟩ hd
    let i : I := ⟨S.toFinset.filter (fun U => 0 < U.V.data.p Y), Finset.mem_powerset.mpr (Finset.filter_subset ..)⟩
    have hp (U) (hu : U ∈ L i) : 0 < U.V.data.p Y :=
      (Finset.mem_filter.mp (show U ∈ i.val from of_decide_eq_true (List.mem_filter.mp hu).2)).2
    have he : (T i).V.data.p Y = 0 := HorizontalDimension.flat_sum Y (R i) (by
      intro U hu
      obtain ⟨hu, he⟩ := List.mem_filter.mp hu
      have ht : U ∉ i.val := by simpa using he
      exact (le_of_not_gt (fun ha => ht (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu, ha⟩))).antisymm
        (Int.natCast_nonneg _))
    have ht := hf i Y (le_whole _) ⟨x, hx, mem_iInter.mp hg i⟩
    rw [he] at ht
    exact ⟨i, hp, he, fun C hc y _ hy =>
      (individual_gain C W (T i) z hc (hT i) (by omega) y hy).trans_le (sub_le_sub_right (rank i) _)⟩
  rintro Y ⟨x, hx, hg⟩ hy i hp
  have ht := hf i Y (le_whole _) ⟨x, hx, mem_iInter.mp hg i⟩
  have hr := (h _ _ (perm i)).2 Y hy hp
  change _ + (T i).V.data.p Y ≤ _ at hr
  unfold b
  omega

end
end ZilberPink.Coordinates.FrozenPower

/-!
## Removing a stationary summand by passing to a power

For each positive-dimensional projection one test bounds the gain
from adjoining the moving system to a contracted system. The same
threshold bounds weak defect from below on projections of
maximal orbit dimension with the indicated positive periods.
-/

namespace ZilberPink.Coordinates.FrozenPower

open Set ModelObj WeightedVariation HorizontalDimension RankSections
noncomputable section

variable {B : ModelObj} {w : ℤ} (W C : WeightedVariation B.M w)
local notation "E" => whole B.X

private theorem partners (hc : C.V.data.p E = 0) (hd : Dense (optimalPoints (C.plus W).V E))
    (G : Set B.X) (hG : IsOpen G) (hn : G.Nonempty) :
    ∃ P : Set B.X, Dense P ∧ P ⊆ optimalPoints (C.plus W).V E ∩ G ∧
      ∀ x ∈ P, ∀ y ∈ P, x ∈ optimalPoints (W.V.frozenPair y) E := by
  have he : (C.plus W).V.data.e = (W.plus C).V.data.e := by
    funext Y
    rw [Variation.source_defect_sdim, Variation.source_defect_sdim]
    exact congrArg (· - sdim Y) (W.V.directSum_rank_comm C.V (C.weight.trans W.weight.symm) Y)
  have ho : optimalPoints (C.plus W).V E = optimalPoints (W.plus C).V E := by
    unfold optimalPoints
    rw [he]
  rw [ho] at hd ⊢
  obtain ⟨S, hS, hs, ht⟩ := DensePartner.mutual_general W C hc hd
  have hn' : Gᶜ ≠ univ := by
    obtain ⟨x, hx⟩ := hn
    exact fun h => (h.ge (mem_univ x)) hx
  exact ⟨S \ Gᶜ, DensePartner.dense_sdiff hS hG.isClosed_compl hn',
    fun _ hx => ⟨hs hx.1, not_not.mp hx.2⟩, fun x hx y hy => ht x hx.1 y hy.1⟩

/-- A stationary summand on a dense set of optimal points can be
removed by testing direct sums on Cartesian powers. Each remaining
coordinate saves at least one in the upper bound on weak defect. The initial cost can be bounded using the stationary
orbit or the source dimension. -/
theorem neat_weight_zero (W C : WeightedVariation B.M 0) (z : B.X)
    (hw : W.V.OrbitFromMonodromy) (hlevel : NeatLevel (W.V.monodromyGroup z))
    (hc : C.V.data.p E = 0) (hd : Dense (optimalPoints (C.plus W).V E))
    (k : ℕ) (hk : min (C.V.data.a E) (sdim E + 1) < (k : ℤ)) :
    Dense (optimalPoints (origin.joint B W k).V (whole (origin.power B k).X)) := by
  obtain ⟨I, hI, T, b, L, G, hG, hn, hT, hfirst, hcomp, hgen⟩ := patterns W z hw hlevel
  haveI := hI
  let D := origin.power B k
  let f := origin.slot_regular B k
  let g := origin.slot B k
  choose F hclosed hproper hbound using fun s : Fin k → I =>
    generic_bound (B := B) W hw G hG hn (L ∘ s) (b ∘ s) (fun Y hY ha i => hgen Y hY ha (s i))
  let H := ⋃ s, F s
  have hH : H ≠ univ := by
    intro he
    obtain ⟨i, hi⟩ := Cover.one_member (whole D.X).isIrreducible F hclosed
      (fun x _ => mem_iUnion.mp (he.ge (mem_univ x)))
    exact hproper i (eq_univ_of_univ_subset hi)
  obtain ⟨P, hP, hPG, hmut⟩ := partners W C hc hd G hG hn
  refine (DensePartner.dense_slots_sdiff origin B hP k (isClosed_iUnion_of_finite hclosed) hH).mono ?_
  rintro q ⟨hq, hq'⟩
  have hm : Mutual (B := B) W q := fun i j => hmut _ (hq j) _ (hq i)
  refine ⟨le_whole _, fun Y _ hY => ?_⟩
  by_contra! hle
  have hy : q ∈ (Y : Set D.X) := hY.le rfl
  let Z := fun i => (f i).imageClosure Y
  have hz (i) : g i q ∈ (Z i : Set B.X) ∩ G := ⟨subset_closure (mem_image_of_mem _ hy), (hPG (hq i)).2⟩
  have hpos (i) : 0 < sdim (Z i) := by
    have hi : point (g i q) ≤ Z i := singleton_subset_iff.mpr (hz i).1
    rcases hi.eq_or_lt with he|hl
    · have hv (x) (hx : x ∈ (Y : Set D.X)) : g i x = g i q := by
        have ht : g i x ∈ (Z i : Set B.X) := subset_closure (mem_image_of_mem _ hx)
        rwa [←he] at ht
      exact (hle.not_gt (constant_strict W hm i hY hv)).elim
    exact (B.point_dim _).symm.trans_lt (sdim_strictMono B.smooth.1 hl)
  choose s hs hp hb using fun i => hcomp (Z i) ⟨_, hz i⟩ (hpos i)
  have ht : weakDefect (B := D) (origin.joint B W k).V Y < ∑ i, (b ∘ s) i := by
    rcases min_lt_iff.mp hk with hk|hk
    · exact flat_upper W C hc hk hy hle (T ∘ s) (b ∘ s) (fun i => hT (s i)) hp
        (fun i => hb i C hc _ (hz i) (hPG (hq i)).1)
    cases k with
    | zero =>
      have := B.point_dim z
      have := (sdim_strictMono B.smooth.1).monotone (le_whole (point z))
      omega
    | succ n =>
      apply flat_upper_dimension W (by omega) hy hle (T ∘ s) (b ∘ s) (fun i => hT (s i)) hp
        (hfirst (s 0) (g 0 q))
      intro i
      exact hb i.succ (W.freeze (g 0 q)) (ShortPower.period_freeze W (g 0 q) E)
        _ (hz i.succ) (hm 0 i.succ)
  exact hq' (mem_iUnion_of_mem s (hbound s Y hs ht hy))

theorem weight_zero (W C : WeightedVariation B.M 0) (hw : W.V.OrbitFromMonodromy)
    (hc : C.V.data.p E = 0) (hd : Dense (optimalPoints (C.plus W).V E))
    (k : ℕ) (hk : min (C.V.data.a E) (sdim E + 1) < (k : ℤ)) :
    Dense (optimalPoints (origin.joint B W k).V (whole (origin.power B k).X)) := by
  obtain ⟨A, f, hf, hs, _, hw', hc', hd', hp, he, ha⟩ :=
    NeatPower.exists_pullback_level C W hw hc hd 4
  apply JointMoving.dense_power_of_pullback W hf hs k
  let x := Classical.arbitrary A.X
  exact neat_weight_zero (pullback hf W) (pullback hf C) x hw'
    (neatLevel_of_principal (.inr rfl) (hp x)) hc' hd' k (by rwa [he, ha])

end
end ZilberPink.Coordinates.FrozenPower

namespace ZilberPink.Coordinates.FrozenPower

open Set ModelObj WeightedVariation HorizontalDimension RankSections
noncomputable section

variable {B : ModelObj} {w : ℤ}
local notation "E" => whole B.X

/-- A constant period summand can be removed from an optimal-point
density test on a moving variation of any weight. The power is on
the original base, with the original moving system in each slot. -/
theorem density (W C : WeightedVariation B.M w) (hw : W.V.OrbitFromMonodromy)
    (hc : C.V.data.p E = 0) (hd : Dense (optimalPoints (C.plus W).V E))
    (k : ℕ) (hk : min (C.V.data.a E) (sdim E + 1) < (k : ℤ)) :
    Dense (optimalPoints (origin.joint B W k).V (whole (origin.power B k).X)) := by
  rw [((adjoint_eq C).plus (adjoint_eq W)).optimal_eq E] at hd
  rw [(adjoint_eq C).orbit E] at hk
  rw [((adjoint_eq W).on_power k).optimal_eq]
  exact weight_zero _ _ (adjoint_moving W hw)
    ((C.V.endomorphisms_period E).trans hc) hd k hk

end
end ZilberPink.Coordinates.FrozenPower
