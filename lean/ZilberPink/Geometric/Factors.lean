import ZilberPink.BKUJointSimple
import ZilberPink.BKUJointNormal
import ZilberPink.OrbitLoss.Factors
import ZilberPink.OrbitLoss.Selection

/-!
# Partitioning the moving factors

Restriction can lower the Hodge and monodromy orbit dimensions.
At neat level we find a finite list of simple moving factors and
compare the contributions of the active and stationary blocks.
-/

/-! ## Monodromy orbit dimension on a Hodge-generic subvariety -/

namespace ZilberPink.Coordinates.Variation

open WeightedVariation SpinSweep
noncomputable section

variable {B : ModelObj} {r s : ℕ} (V : Variation B.M r)

/-- Freezing any one fiber accounts for all stationary directions.
The remaining increase in orbit dimension is exactly the moving rank. -/
theorem frozenPair_moving_rank (x : B.X) :
    (V.frozenPair x).data.a (whole B.X) = V.pointOrbitRank x + V.monodromyOrbitRank x := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth B.smooth x
  let U := D.moving.weighted
  let W := D.fixed.weighted
  let C := D.joint.freeze x
  have h := Preserves.joint (B := B) (U := V.asWeighted) D
  have hc : Preserves (B := B) (V.asWeighted.freeze x) C :=
    ⟨representation_freeze h.represents x, fun Y =>
      ((V.pullback_ranks (B.M.regular_const B.M x) B.smooth Y).2.trans (h.orbit _)).trans
        (D.joint.V.pullback_ranks (B.M.regular_const B.M x) B.smooth Y).2.symm⟩
  have hw : C.V.LocalHodgeRepresentation W.V :=
    (representation_freeze (MovingField.right U W) x).trans
      (W.freeze_quotient_of_period_zero B.smooth D.zero x).representation
  have he : Preserves (B := B) (C.plus D.joint) (C.plus U) :=
    .of_both (representation_plus (.refl _) (MovingField.left U W))
      (representation_pair (MovingField.left C U)
        (representation_pair (MovingField.right C U) ((MovingField.left C U).trans hw)))
  have hr := ((hc.plus h).trans he).orbit (whole B.X)
  have ha : C.V.data.a (whole B.X) = V.pointOrbitRank x := by
    obtain ⟨y,_,hy⟩ := (C.V.domain_isGreatest (whole B.X)).1
    exact hy.symm.trans (h.point_eq x).symm
  have hf : (C.plus U).V.data.a (whole B.X) = C.V.data.a (whole B.X) + U.V.data.a (whole B.X) :=
    directSum_generic_additive C.V (C.weight.trans U.weight.symm) D.fullLie (D.joint.V.freeze_transport x)
  exact hr.trans (hf.trans (congrArg₂ (· + ·) ha (D.orbitRank_at x).symm))

variable {V} {W : Variation B.M s}

theorem LocalHodgeRepresentation.monodromy_rank_le (h : V.LocalHodgeRepresentation W) (x : B.X) :
    W.monodromyOrbitRank x ≤ V.monodromyOrbitRank x := by
  letI := B.M.t1
  have hf : (V.frozenPair x).LocalHodgeRepresentation (W.frozenPair x) :=
    representation_plus (U := V.asWeighted.freeze x) (U' := W.asWeighted.freeze x)
      (W := V.asWeighted) (W' := W.asWeighted) (h.pullback (B.M.regular_const B.M x)) h
  have he := hf.increment B.smooth (le_whole (ZilberPink.point x))
  rw [domain_point, domain_point, frozenPair_point, frozenPair_point,
    frozenPair_moving_rank (B := B), frozenPair_moving_rank (B := B)] at he
  omega

theorem LocalHodgeRepresentation.restricted_monodromy_le (h : V.LocalHodgeRepresentation W)
    (Y : Subvariety B.X) : W.restrictedMonodromyRank Y ≤ V.restrictedMonodromyRank Y := by
  let P := AnchorSpread.piece B Y
  exact (h.pullback P.regular).monodromy_rank_le (B := P.B) _

variable (V) {Y : Subvariety B.X} {z : B.X}

theorem restrictedMonodromyRank_le (Y : Subvariety B.X) (z : B.X) :
    V.restrictedMonodromyRank Y ≤ V.monodromyOrbitRank z := by
  let P := AnchorSpread.piece B Y
  let x := Classical.arbitrary P.B.X
  rw [V.monodromyOrbitRank_constant z (P.val x)]
  exact Filtered.rank_mono _ (V.lie_monodromy_pullback_le P.regular x)

/-- At a maximal point of the restriction, Hodge genericity identifies
the two generic groups in the same marking. The restricted monodromy
Lie algebra is then a rational ideal in the ambient one. -/
theorem restricted_rank_of_simple
    (hs : NoProperRationalIdeal (lieSpace (V.rational_algebraicMonodromy z)))
    (ha : V.data.a Y = V.data.a (whole B.X)) (hp : 0 < V.data.p Y) :
    V.restrictedMonodromyRank Y = V.monodromyOrbitRank z := by
  let P := AnchorSpread.piece B Y
  let T := V.pullback P.regular
  obtain ⟨x,hx,hr⟩ := (T.domain_isGreatest (whole P.B.X)).1
  have ha' : V.pointOrbitRank (P.val x) = V.data.a (whole B.X) := by
    change T.pointOrbitRank x = _
    rw [hr, (V.pullback_ranks P.regular B.smooth _).2, P.image_of_whole, ha]
  have he : V.genericGroup (P.val x) = T.genericGroup x := by
    rw [T.genericGroup_eq_of_max P.B.smooth (T.group_of_max_orbit_smooth P.B.smooth hx hr),
      V.genericGroup_eq_of_max B.smooth (V.group_of_max_orbit_smooth B.smooth (Set.mem_univ _) ha')]
    rfl
  have hp' : 0 < T.data.p (whole P.B.X) := by rwa [V.pullback_period P.regular B.smooth _, P.image_of_whole]
  have hh := V.pullback_lie_eq_of_normalizes P.regular x (V.noProperRationalIdeal_at hs _) hp'
    (fun _ h => (T.rational_algebraicMonodromy x).groupNormalizer_le (T.normalMonodromy_smooth P.B.smooth x (he ▸ h)))
  rw [V.restrictedMonodromyRank_eq P.regular P.image_of_whole x, V.monodromyOrbitRank_constant z (P.val x)]
  exact congrArg (Filtered.rank (parabolicSpace V.label (V.H (P.val x) (P.val x)))) hh

variable {V}

private theorem empty_orbit (w : ℤ) (Y : Subvariety B.X) : (empty B.M w).V.data.a Y = 0 := by
  obtain ⟨_,_,he⟩ := ((empty B.M w).V.domain_isGreatest Y).1
  rw [← he]
  exact Filtered.rank_eq_zero_of_le fun T _ => by
    rw [Subsingleton.elim (α := Mat 0) T 0]
    exact Submodule.zero_mem _

/-- Both the moving rank and the remaining stationary orbit dimension
are subadditive, even on a singular irreducible input. -/
theorem plus_monodromy_bounds {w : ℤ} (U T : WeightedVariation B.M w) (Y : Subvariety B.X) :
    (U.plus T).V.restrictedMonodromyRank Y ≤ U.V.restrictedMonodromyRank Y + T.V.restrictedMonodromyRank Y ∧
    (U.plus T).V.data.a Y - (U.plus T).V.restrictedMonodromyRank Y ≤
      U.V.data.a Y - U.V.restrictedMonodromyRank Y + (T.V.data.a Y - T.V.restrictedMonodromyRank Y) := by
  let P := AnchorSpread.piece B Y
  let x := Classical.arbitrary P.B.X
  let V := U.V.pullback P.regular
  let W := T.V.pullback P.regular
  have hw : V.weight = W.weight := U.weight.trans T.weight.symm
  let J := V.directSum W hw
  have hb := JointCentralizer.generic_blocks V W hw x
  have hn := J.lie_algebraicMonodromy_le P.B.smooth x
  constructor
  · have h := (JointCentralizer.block_rank_bounds V W hw x (G := lieSpace (J.rational_algebraicMonodromy x))
      (fun _ ht => hb _ (hn ht))).2
    obtain ⟨hl,hr⟩ := V.monodromy_projections W x hw
    rw [hl,hr] at h
    exact h
  have hc := JointCentralizer.upper V W hw x hb hn
  obtain ⟨hl,hr⟩ := V.generic_projections W x hw
  rw [hl,hr,← V.domain_eq_generic_rank x,← W.domain_eq_generic_rank x] at hc
  have he (R : WeightedVariation B.M w) : (R.V.pullback P.regular).data.a (whole P.B.X) = R.V.data.a Y :=
    (R.V.pullback_ranks P.regular B.smooth _).2.trans (congrArg R.V.data.a P.image_of_whole)
  rw [← he (U.plus T), ← he U, ← he T]
  change J.data.a (whole P.B.X) - J.monodromyOrbitRank x ≤ _
  rw [J.domain_eq_monodromy_add_centralizer x, monodromyOrbitRank, add_sub_cancel_left]
  exact hc

theorem sum_orbit_of_full {w : ℤ} (L : List (WeightedVariation B.M w)) (Y : Subvariety B.X)
    (h : ∀ U ∈ L, U.V.restrictedMonodromyRank Y = U.V.data.a Y) :
    (sum L).V.restrictedMonodromyRank Y = (sum L).V.data.a Y := by
  apply le_antisymm ((sum L).V.restrictedMonodromyRank_bounds Y).2
  induction L with
  | nil =>
      exact (empty_orbit w Y).le.trans
        ((Int.natCast_nonneg _).trans ((empty B.M w).V.restrictedMonodromyRank_bounds Y).1)
  | cons U L ih =>
      have hu := h U (List.mem_cons_self ..)
      have ht := ih (fun T hT => h T (List.mem_cons_of_mem _ hT))
      have hb := (plus_monodromy_bounds U (sum L) Y).2
      change (U.plus (sum L)).V.data.a Y ≤ (U.plus (sum L)).V.restrictedMonodromyRank Y
      omega

variable (V)

/-- The sum must account for every moving direction on the base.
No additive dimension or independence assumption is made on its summands. -/
theorem strongly_positive_rank {w : ℤ} {L : List (WeightedVariation B.M w)}
    (hr : V.LocalHodgeRepresentation (sum L).V)
    (hm : V.monodromyOrbitRank z ≤ (sum L).V.data.a (whole B.X))
    (hs : ∀ U ∈ L, NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)) ∧
      U.V.OrbitFromMonodromy)
    (ha : V.data.a Y = V.data.a (whole B.X)) (hp : ∀ U ∈ L, 0 < U.V.data.p Y) :
    V.restrictedMonodromyRank Y = V.monodromyOrbitRank z := by
  have he (T : WeightedVariation B.M w) (h : V.LocalHodgeRepresentation T.V) :
      T.V.data.a Y = T.V.data.a (whole B.X) := by
    have hi := h.increment B.smooth (le_whole Y)
    exact le_antisymm (T.V.domain_mono (le_whole Y)) (by omega)
  have hf := sum_orbit_of_full L Y fun U hU => by
    obtain ⟨hu,ht⟩ := hs U hU
    have hg := he U (hr.trans (quotient_of_mem hU).representation)
    exact (U.V.restricted_rank_of_simple hu hg (hp U hU)).trans ((ht.at_point z).trans hg.symm)
  rw [← he (sum L) hr, ← hf] at hm
  exact le_antisymm (V.restrictedMonodromyRank_le Y z) (hm.trans (hr.restricted_monodromy_le Y))

/-- On a neat base, the rationally irreducible moving adjoint factors
provide a single detecting list for all Hodge-generic subvarieties. -/
theorem exists_moving_rank_factors (hn : NeatLevel (V.monodromyGroup z)) :
    ∃ L : List (WeightedVariation B.M 0),
      (∀ U ∈ L, IrreducibleFactors.NeatFactor (B := B) z U) ∧
      V.LocalHodgeRepresentation (sum L).V ∧ V.monodromyOrbitRank z = (sum L).V.data.a (whole B.X) := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth B.smooth z
  by_cases hp : 0 < D.s
  · obtain ⟨L,hL,_,h⟩ := IrreducibleFactors.neat_decompose (B := B) D.moving.weighted
      (hn.moving D) D.fullLie (D.moving_rank_at z) hp
    exact ⟨L,hL,(V.endSubsystem_representation B.smooth z D.moving).trans h.represents,
      (D.orbitRank_at z).trans (h.orbit _)⟩
  have hm : lieSpace (V.rational_algebraicMonodromy z) = ⊥ :=
    Submodule.finrank_eq_zero.mp (D.rank_eq.symm.trans (by omega))
  have h : V.monodromyOrbitRank z = 0 := Filtered.rank_eq_zero_of_le (hm.le.trans bot_le)
  exact ⟨[], by simp, representation_empty V 0, h.trans (empty_orbit 0 _).symm⟩

end
end ZilberPink.Coordinates.Variation

/-! ## Partitions of the moving factors by period dimension -/

namespace ZilberPink.Coordinates.Variation

open WeightedVariation SpinSweep IrreducibleFactors

noncomputable section

variable {B : ModelObj} {r s : ℕ} {V : Variation B.M r} {W : Variation B.M s}

/-- The moving rank lost under restriction cannot increase under
a local Hodge representation. Freeze a fiber in a smooth piece of
the input so the same point rank cancels on both sides. -/
theorem LocalHodgeRepresentation.monodromy_increment (h : V.LocalHodgeRepresentation W)
    (Y : Subvariety B.X) (z : B.X) :
    V.restrictedMonodromyRank Y - W.restrictedMonodromyRank Y ≤
      V.monodromyOrbitRank z - W.monodromyOrbitRank z := by
  let P := AnchorSpread.piece B Y
  let x := Classical.arbitrary P.B.X
  let y := P.val x
  have he {n : ℕ} (T : Variation B.M n) :
      (T.frozenPair y).data.a Y = T.pointOrbitRank y + T.restrictedMonodromyRank Y := by
    have hh := (T.frozenPair y).pullback_ranks P.regular B.smooth (whole P.B.X)
    rw [P.image_of_whole] at hh
    exact hh.2.symm.trans ((T.pullback P.regular).frozenPair_moving_rank (B := P.B) x)
  have hf : (V.frozenPair y).LocalHodgeRepresentation (W.frozenPair y) :=
    representation_plus (U := V.asWeighted.freeze y) (U' := W.asWeighted.freeze y)
      (W := V.asWeighted) (W' := W.asWeighted) (h.pullback (B.M.regular_const B.M y)) h
  have hi := hf.increment B.smooth (le_whole Y)
  rw [he V,he W,V.frozenPair_moving_rank y,W.frozenPair_moving_rank y,
    V.monodromyOrbitRank_constant y z, W.monodromyOrbitRank_constant y z] at hi
  omega

theorem restricted_rank_zero (V : Variation B.M r) {Y : Subvariety B.X} (hp : V.data.p Y = 0) :
    V.restrictedMonodromyRank Y = 0 := by
  let P := AnchorSpread.piece B Y
  let x := Classical.arbitrary P.B.X
  let U := V.pullback P.regular
  have h : U.data.p (whole P.B.X) = 0 := by rwa [V.pullback_period P.regular B.smooth _, P.image_of_whole]
  have hm : lieSpace (U.rational_algebraicMonodromy x) = ⊥ :=
    Submodule.finrank_eq_zero.mp (U.monodromyDimension_zero_of_period_zero x h)
  exact Filtered.rank_eq_zero_of_le (hm.le.trans bot_le)

variable {z : B.X}
local notation "M" => WeightedVariation B.M 0
local notation "b" => whole B.X

private theorem list_rank_bound (L : List M) :
    (sum L).V.data.a b ≤ (L.map (fun U => U.V.data.a b)).sum := by
  induction L with
  | nil => exact (empty_orbit 0 _).le
  | cons U L ih =>
      exact (U.V.directSum_domain_le (sum L).V (U.weight.trans (sum L).weight.symm) _).trans (add_le_add_right ih _)

open private independent_or_redundant from ZilberPink.OrbitLoss.Selection in
private theorem independent_list (L : List M) (h : ∀ U ∈ L, NeatFactor (B := B) z U) :
    ∃ K : List M, K ⊆ L ∧ Preserves (B := B) (sum L) (sum K) ∧
      (sum K).V.data.a b = (K.map (fun U => U.V.data.a b)).sum := by
  induction L with
  | nil => exact ⟨[], by simp, ⟨.refl _, fun _ => rfl⟩, empty_orbit 0 _⟩
  | cons U L ih =>
      obtain ⟨K,hK,he,hg⟩ := ih (fun T ht => h T (List.mem_cons_of_mem _ ht))
      have hu := h U (List.mem_cons_self ..)
      have ht : Preserves (B := B) (sum (U::L)) (U.plus (sum K)) :=
        Preserves.plus ⟨.refl _, fun _ => rfl⟩ he
      rcases independent_or_redundant U (sum K) hu.full hu.simple with ha | ha
      · refine ⟨U::K, ?_, ht, ha.trans (congrArg (U.V.data.a b + ·) hg)⟩
        intro T hT
        exact List.mem_cons.mpr ((List.mem_cons.mp hT).imp_right fun ht => hK ht)
      exact ⟨K, fun _ hh => List.mem_cons_of_mem _ (hK hh), ht.trans ha, hg⟩

/-- A single list works for all partitions. A period-zero block
contributes no monodromy on any input. On a Hodge-generic input
each positive slot in the other block contributes its full rank. -/
theorem exists_period_splitting (V : Variation B.M r) (hn : NeatLevel (V.monodromyGroup z)) :
    ∃ L : List M, (∀ U ∈ L, NeatFactor (B := B) z U) ∧
      V.LocalHodgeRepresentation (sum L).V ∧ V.monodromyOrbitRank z = (sum L).V.data.a b ∧
      ∀ J T : List M, (J ++ T).Perm L →
        (∀ W, (sum T).V.data.p W = 0 → V.restrictedMonodromyRank W ≤ (sum J).V.data.a b) ∧
        (∀ Z, V.data.a Z = V.data.a b → (∀ U ∈ J, 0 < U.V.data.p Z) →
          (sum J).V.data.a b + (sum T).V.data.p Z ≤ V.restrictedMonodromyRank Z) := by
  obtain ⟨K,hK,hv,hr⟩ := V.exists_moving_rank_factors hn
  obtain ⟨L,hLK,he,ha⟩ := independent_list K hK
  have hL : ∀ U ∈ L, NeatFactor (B := B) z U := fun U hu => hK U (hLK hu)
  have h := hv.trans he.represents
  have hm := hr.trans (he.orbit b)
  refine ⟨L,hL,h,hm,fun J T hperm => ?_⟩
  let A := sum J
  let C := sum T
  let D := A.plus C
  have same : Preserves (B := B) (sum L) D := by
    change Preserves (B := B) (sum L) ((sum J).plus (sum T))
    rw [← sum_append]
    exact .of_both (representation_sum _ fun _ hu => (quotient_of_mem (hperm.mem_iff.mp hu)).representation)
      (representation_sum _ fun _ hu => (quotient_of_mem (hperm.mem_iff.mpr hu)).representation)
  have hd : D.V.data.a b = A.V.data.a b + C.V.data.a b := by
    apply le_antisymm (A.V.directSum_domain_le C.V (A.weight.trans C.weight.symm) _)
    change _ ≤ D.V.data.a b
    rw [← same.orbit,ha,← (hperm.map (fun U => U.V.data.a b)).sum_eq, List.map_append,List.sum_append]
    exact add_le_add (list_rank_bound J) (list_rank_bound T)
  have hD : V.LocalHodgeRepresentation D.V := h.trans same.represents
  have full (R : List M) (hR : R ⊆ L) (Z : Subvariety B.X)
      (hg : V.data.a Z = V.data.a b) (hp : ∀ U ∈ R, 0 < U.V.data.p Z) :
      (sum R).V.restrictedMonodromyRank Z = (sum R).V.data.a Z := by
    apply sum_orbit_of_full R Z
    intro U hu
    have hf := hL U (hR hu)
    have hi := (h.trans (quotient_of_mem (hR hu)).representation).increment B.smooth (le_whole Z)
    have hu' : U.V.data.a Z = U.V.data.a b :=
      le_antisymm (U.V.domain_mono (le_whole Z)) (by omega)
    exact (U.V.restricted_rank_of_simple hf.simple hu' (hp U hu)).trans
      ((hf.full.orbitFromMonodromy.at_point z).trans hu'.symm)
  have hk := full (J ++ T) (fun _ hu => hperm.mem_iff.mp hu) b rfl
    (fun U hu => (hL U (hperm.mem_iff.mp hu)).positive)
  rw [sum_append] at hk
  have hn' : V.monodromyOrbitRank z ≤ D.V.monodromyOrbitRank z :=
    ((hm.trans (same.orbit b)).trans hk.symm).le.trans (D.V.restrictedMonodromyRank_le b z)
  constructor
  · intro W hz
    have hi := hD.monodromy_increment W z
    have ht : D.V.restrictedMonodromyRank W ≤ A.V.restrictedMonodromyRank W + C.V.restrictedMonodromyRank W :=
      (plus_monodromy_bounds A C W).1
    rw [C.V.restricted_rank_zero hz,add_zero] at ht
    exact (show V.restrictedMonodromyRank W ≤ A.V.restrictedMonodromyRank W by omega).trans
      ((A.V.restrictedMonodromyRank_bounds W).2.trans (A.V.domain_mono (le_whole W)))
  intro Z hg hp
  have hj : J ⊆ L := fun _ hu => hperm.mem_iff.mp (List.mem_append_left T hu)
  have he' : A.V.restrictedMonodromyRank Z = A.V.data.a Z := full J hj Z hg hp
  have hi := hD.increment B.smooth (le_whole Z)
  have ht := (plus_monodromy_bounds A C Z).2
  change D.V.data.a Z - D.V.restrictedMonodromyRank Z ≤ _ at ht
  have hc := C.V.domain_mono (le_whole Z)
  have hp' := (C.V.restrictedMonodromyRank_bounds Z).1
  have hv := hD.restricted_monodromy_le Z
  change A.V.data.a b + C.V.data.p Z ≤ V.restrictedMonodromyRank Z
  omega

end
end ZilberPink.Coordinates.Variation
