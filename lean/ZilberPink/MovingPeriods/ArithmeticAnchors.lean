import ZilberPink.MovingPeriods.PartnerBound
import ZilberPink.TernaryDescent.Frozen
import ZilberPink.TernaryRigidity.Orbits
import ZilberPink.MovingPeriods.Powers
import ZilberPink.BKUConstantGainPower

/-!
# Stationary contributions on the arithmetic envelope

Square specialness of the moving system suffices. The stationary
system can have arbitrary rank and field of definition.
-/

namespace ZilberPink.Coordinates.FrozenOne
open Set RankSections WeightedVariation ModelConjugation Dominant
noncomputable section
variable {B : ModelObj} {w : ℤ} (W C : WeightedVariation B.M w)
    (hc : C.V.data.p (whole B.X) = 0) (hb : B.M.StableOverAlgebraics)
local notation "D" => B.product B
local notation "J" => WeightedVariation.V (W.externalPair (A := B) (B := B) W)

include hc in
/-- The criterion on two sites needs to be tested only if the
second is optimal for the pair frozen at the first. -/
theorem finite_stationary_of_envelopes (Y : Subvariety B.X) (S : Set B.X)
    (ho : S ⊆ optimalPoints (W.plus C).V Y)
    (hy : ∀ x ∈ S, hb.envelope (point x) ≤ Y)
    (hf : ∀ x ∈ S, W.V.RestrictedFull (B := B) (hb.envelope (point x)))
    (hg : ∀ u ∈ S, ∀ x ∈ S, x ∈ optimalPoints (W.V.frozenPair u) Y →
      (J).envelopeGain (B := D) (square_stable hb) (point (Secants.pair B u x)) = 0) : S.Finite := by
  obtain ⟨F, hF, hfin, hcover⟩ := exists_finite_samples W C hc S
  refine (hfin.biUnion (fun u _ => finite_envelope_partners hb W Y u)).subset fun x hx => ?_
  obtain ⟨u, hu, hx'⟩ := hcover (inside (Y : Set B.X)) (point x) (ho hx) ⟨x, rfl, hx⟩
  exact mem_iUnion₂.mpr ⟨u, hu, hx', hy x hx, hf x hx, hg u (hF hu) x hx hx'⟩

include hc in
/-- Even if the sum has nonarithmetic specials, the indicated
region contributes only finitely many optimal points. -/
theorem finite_stationary_envelope_full (hs : PairDrop.SquareSpecials (B := B) W) (Y : Subvariety B.X) :
    {x ∈ optimalPoints (W.plus C).V Y |
      hb.envelope (point x) ≤ Y ∧ W.V.RestrictedFull (B := B) (hb.envelope (point x))}.Finite := by
  refine finite_stationary_of_envelopes W C hc hb Y _ (fun _ hx => hx.1)
    (fun _ hx => hx.2.1) (fun _ hx => hx.2.2) ?_
  intro u _ x _ _
  have h : (W.V.productSum W.V rfl).ArithmeticSpecials (B := D) := hs
  have he (T : Subvariety (D).X) : (J).data.a T = (W.V.productSum W.V rfl).data.a T :=
    Variation.directSum_rank_comm (B := D) (W.V.pullback (B.M.regular_snd B.M))
      (W.V.pullback (B.M.regular_fst B.M)) rfl T
  exact sub_eq_zero.mpr ((he _).trans ((h.domain_envelope (square_stable hb) _).trans (he _).symm))

end
end ZilberPink.Coordinates.FrozenOne

namespace ZilberPink.Coordinates.Variation.MonodromySplit
open RankSections Fuchsian.SpinSquare.Dimension
noncomputable section
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X} (D : V.MonodromySplit B.smooth z)

theorem joint_optimal_points (Y : Subvariety B.X) :
    optimalPoints D.joint.V Y = optimalPoints V Y := by
  have he : D.joint.V.data.e = V.data.e := by
    funext T
    rw [source_defect_sdim, source_defect_sdim, D.orbit]
  unfold optimalPoints
  rw [he]

/-- No maximality or horizontal inequality is needed. The
criterion concerns restricted monodromy of the moving adjoint
on the smallest arithmetic subvariety containing the point. -/
theorem finite_ternary_envelope_full (hb : B.M.StableOverAlgebraics)
    (ht : TernaryIdeals (A := B) D) (Y : Subvariety B.X) (hY : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X)) :
    {x ∈ optimalPoints V Y | D.moving.variation.RestrictedFull (B := B) (hb.envelope (point x))}.Finite := by
  have hm := SpinProduct.full_moving ht
  have hs : PairDrop.SquareSpecials (B := B) D.moving.weighted :=
    (hm.external hm rfl).arithmetic (Dominant.square_stable hb)
  rw [← D.joint_optimal_points Y]
  refine (FrozenOne.finite_stationary_envelope_full D.moving.weighted D.fixed.weighted D.zero hb hs Y).subset ?_
  exact fun _ hx => ⟨hx.1, hb.envelope_le hY hx.1.1, hx.2⟩

end
end ZilberPink.Coordinates.Variation.MonodromySplit

/-!
## Transcendental optima with simple moving monodromy

A horizontal estimate forcing positive motion of a pair suffices.
There is no horizontal comparison with the full orbit dimension.
-/

namespace ZilberPink.Coordinates.FrozenOne
open Set RankSections OrbitLoss WeightedVariation ModelConjugation Dominant
open private partner_lt from ZilberPink.MovingPeriods.HorizontalAnchors
noncomputable section
variable {B : ModelObj} {w : ℤ} (W C : WeightedVariation B.M w)
    (hc : C.V.data.p (whole B.X) = 0) (hb : B.M.StableOverAlgebraics) {z : B.X}
    (hf : W.V.FullMonodromyLie B.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (W.V.rational_algebraicMonodromy z)))
local notation "D" => B.product B
local notation "J" => WeightedVariation.V (W.externalPair (A := B) (B := B) W)
local notation "a" => W.V.data.a (whole B.X)

private theorem envelope_pos {x : B.X} (hn : ¬ B.M.AlgebraicPoint x) :
    0 < sdim (hb.envelope (point x)) := by
  have h : point x ≠ hb.envelope (point x) := fun he =>
    hn ((hb.singleton_iff_algebraicPoint x).mp ((hb.envelope_eq_iff _).mp he.symm))
  exact (B.point_dim x).symm.trans_lt (sdim_strictMono B.smooth.1 (lt_of_le_of_ne (hb.le_envelope _) h))

include hc in
theorem stationary_variesAt {Y : Subvariety B.X} {x : B.X} (hx : x ∈ optimalPoints (W.plus C).V Y) :
    W.V.VariesAt (B := B) Y x := by
  intro S hy hu hd
  rw [← congrFun (ShortPower.period_plus_fixed (A := B) W C hc) S]
  exact (W.plus C).V.variesAt_of_optimal hx S hy hu hd

include hc hb hf hs in
theorem finite_stationary_simple_transcendental (Y : Subvariety B.X)
    (hY : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X)) :
    {x ∈ optimalPoints (W.plus C).V Y | W.V.pointOrbitRank x = a ∧ ¬ B.M.AlgebraicPoint x ∧
      ∃ p : ℤ, W.V.PeriodCodimAt (B := B) x p ∧ pointHorizontalRank (B := B) W.V x < 2 * p}.Finite := by
  refine finite_stationary_of_envelopes W C hc hb Y _ (fun _ hx => hx.1)
    (fun _ hx => hb.envelope_le hY hx.1.1) ?_ ?_
  · intro x hx
    exact W.V.restrictedFull_through hf hs hx.2.1 (stationary_variesAt W C hc hx.1)
      (hb.envelope_le hY hx.1.1) (hb.le_envelope _ rfl) (envelope_pos hb hx.2.2.1)
  intro u hu x hx hopt
  have hd := (envelope_pos hb hx.2.2.1).trans_le ((sdim_strictMono B.smooth.1).monotone (hb.envelope_le hY hx.1.1))
  have hl := partner_lt W W hd hopt hx.2.1
  obtain ⟨p, hp, h₁⟩ := hu.2.2.2
  obtain ⟨q, hq, h₂⟩ := hx.2.2.2
  have hh : min (pointHorizontalRank (B := B) W.V u) (pointHorizontalRank (B := B) W.V x) < p + q := by omega
  exact W.external_gain_of_horizontal W hf hs hf hs (square_stable hb) hu.2.1 hx.2.1 hl hp hq hh

end
end ZilberPink.Coordinates.FrozenOne

namespace ZilberPink.Coordinates.Variation.MonodromySplit
open RankSections OrbitLoss
noncomputable section
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X} (D : V.MonodromySplit B.smooth z)

/-- On an arithmetic input, only finitely many nonalgebraic
optimal points have maximal moving rank and horizontal dimension
below twice the input dimension. This includes horizontal dimension
equal to the full orbit dimension. -/
theorem finite_transcendental_moving_points (hb : B.M.StableOverAlgebraics)
    (hs : NoProperRationalIdeal (lieSpace (V.rational_algebraicMonodromy z)))
    (Y : Subvariety B.X) (hY : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X)) :
    let W := D.moving.variation
    {x ∈ optimalPoints V Y | W.pointOrbitRank x = W.data.a (whole B.X) ∧
      pointHorizontalRank (B := B) W x < 2 * sdim Y ∧ ¬ B.M.AlgebraicPoint x}.Finite := by
  intro W
  have h := FrozenOne.finite_stationary_simple_transcendental D.moving.weighted D.fixed.weighted D.zero hb
    D.fullLie (D.moving_simple hs) Y hY
  refine h.subset fun x hx => ⟨(D.joint_optimal_points Y).symm ▸ hx.1, hx.2.1, hx.2.2.2, sdim Y, ?_, hx.2.2.1⟩
  intro S hu he
  exact V.periodCodimAt_of_optimal hx.1 S hu ((congrFun D.moving_period S).symm.trans he)

end
end ZilberPink.Coordinates.Variation.MonodromySplit

/-! ## Testing restricted fullness factor by factor -/

namespace ZilberPink.Coordinates.Variation
open Set Dominant HodgeSum WeightedVariation
noncomputable section

variable {B : ModelObj} {r s : ℕ} {V : Variation B.M r} {W : Variation B.M s} {z : B.X}

/-- Monodromy can be linked across the two factors. Elements
commuting with it in the generic Lie algebra project into the
corresponding centralizers on each factor. -/
theorem FullMonodromyLie.sum_of_full (hv : V.FullMonodromyLie B.smooth z)
    (hw : W.FullMonodromyLie B.smooth z) (he : V.weight = W.weight) :
    (V.directSum W he).FullMonodromyLie B.smooth z := by
  let U := V.directSum W he
  have h : rest (B := B) U z = ⊥ := by
    refine bot_unique fun X hx => ?_
    obtain ⟨hc, hr⟩ := rest_right V W he z hv hx
    have hm : (projRight r s).l X ∈ lieSpace (W.rational_algebraicMonodromy z) := hw.ge hr.1
    have hz : (projRight r s).l X = 0 := Submodule.disjoint_def.mp
      (W.disjoint_monodromyCentralizer z B.smooth (B.M.fixedPart B.smooth)) _ hm hr.2
    rw [hc, hz, Transvection.block_zero]
    exact Submodule.zero_mem _
  change mon U z = gen U z
  rw [gen_split, h, sup_bot_eq]

theorem RestrictedFull.sum_of_full {w : ℤ} (L : List (WeightedVariation B.M w)) {S : Subvariety B.X}
    (hf : ∀ U ∈ L, U.V.RestrictedFull (B := B) S) :
    (sum L).V.RestrictedFull (B := B) S := by
  let P := AnchorSpread.piece B S
  let x := Classical.arbitrary P.B.X
  induction L with
  | nil => exact fullMonodromyLie_rank_zero ((emptyVariation B.M w).pullback P.regular) P.B.smooth x
  | cons U L ih =>
    have h₁ := hf U (by simp)
    have h₂ := ih (fun T ht => hf T (List.mem_cons_of_mem _ ht))
    exact FullMonodromyLie.sum_of_full (B := P.B) h₁ h₂ (U.weight.trans (sum L).weight.symm)

end
end ZilberPink.Coordinates.Variation

/-!
## Powers of an arithmetic curve

A slot with a transcendental value varies along the arithmetic
envelope. If all slots vary, full monodromy restricts to full
monodromy on the envelope, regardless of links among the slots.
-/

namespace ZilberPink.Coordinates.ModelObj
open Set WeightedVariation SpinProduct Fuchsian.SpinSquare.Dimension
noncomputable section
variable (D B : ModelObj) {w : ℤ} (W : WeightedVariation B.M w)

theorem joint_fullTernary (hf : FullTernary (A := B) W.V) (k : ℕ) :
    FullTernary (A := D.power B k) (D.joint B W k).V := by
  induction k with
  | zero =>
    let x := Classical.arbitrary D.X
    obtain ⟨E⟩ := (emptyVariation D.M w).exists_monodromySplit_smooth D.smooth x
    exact ⟨x, E, TernaryIdeals.of_small (A := D) E (.inl (by decide)),
      Variation.fullMonodromyLie_rank_zero (emptyVariation D.M w) D.smooth x⟩
  | succ k ih =>
    rw [joint_succ]
    exact ih.external hf (W.weight.trans (D.joint B W k).weight.symm)

variable (hD : D.M.StableOverAlgebraics) (hB : B.M.StableOverAlgebraics) (k : ℕ)
local notation "P" => D.power B k
local notation "hA" => D.power_stable B hD hB k
local notation "J" => D.joint B W k

theorem envelope_slot {x : (P).X} (i : Fin k) :
    (D.slot_regular B k i).imageClosure ((hA).envelope (point x)) =
      hB.envelope (point (D.slot B k i x)) := by
  rw [(D.slot_regular B k i).imageClosure_envelope (hA) hB (fun σ y => D.slot_act B hD hB k σ i y)]
  apply congrArg hB.envelope
  apply SetLike.coe_injective
  change closure (D.slot B k i '' {x}) = {D.slot B k i x}
  rw [image_singleton, isClosed_singleton.closure_eq]

theorem full_on_envelope_of_slots {x : (P).X}
    (hx : ∀ i, W.V.RestrictedFull (B := B) (hB.envelope (point (D.slot B k i x)))) :
    (J).V.RestrictedFull (B := P) ((hA).envelope (point x)) := by
  apply Variation.RestrictedFull.sum_of_full
  intro T hT
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hT
  apply (W.V.pullback_restrictedFull (A := P) (B := B) (D.slot_regular B k i) _).mpr
  rw [D.envelope_slot B hD hB k i]
  exact hx i

include hD hB in
theorem finite_transcendental_slots (hf : FullTernary (A := B) W.V) (hd : sdim (whole B.X) ≤ 1)
    (C : WeightedVariation (P).M w) (hc : C.V.data.p (whole (P).X) = 0)
    (Y : Subvariety (P).X) (hy : Chow.DefinedOverAlgebraics (P).M.chow (Y : Set (P).X)) :
    {x ∈ RankSections.optimalPoints ((J).plus C).V Y | ∀ i, ¬ B.M.AlgebraicPoint (D.slot B k i x)}.Finite := by
  have ht := D.joint_fullTernary B W hf k
  have hs : PairDrop.SquareSpecials (B := P) (J) :=
    (ht.external ht rfl).arithmetic (Dominant.square_stable (hA))
  obtain ⟨z, _, _, hz⟩ := hf
  refine (FrozenOne.finite_stationary_envelope_full (J) C hc (hA) hs Y).subset fun x hx =>
    ⟨hx.1, (hA).envelope_le hy hx.1.1, D.full_on_envelope_of_slots B W hD hB k ?_⟩
  intro i
  let u := D.slot B k i x
  have hu : hB.envelope (point u) = whole B.X := by
    by_contra hn
    obtain ⟨v, hv⟩ := eq_point_of_lt_curve B.smooth.1 hd hn
    have hm : point u ≤ point v := (hB.le_envelope (point u)).trans_eq hv
    have he : u = v := hm rfl
    rw [← he] at hv
    exact hx.2 i ((hB.singleton_iff_algebraicPoint u).mp ((hB.envelope_eq_iff _).mp hv))
  rw [hu]
  exact Dominant.restricted_whole W hz

end
end ZilberPink.Coordinates.ModelObj

/-!
## Ternary moving ideals on a curve with arbitrary fixed summands

The moving adjoints of the individual slots carry the hypothesis.
Both the original system and an extra fixed variation on the
power may have further stationary contributions.
-/

namespace ZilberPink.Coordinates.ModelObj
open Set WeightedVariation SpinProduct SpinSweep RankSections
noncomputable section
variable (B : ModelObj) {w : ℤ} (W : WeightedVariation B.M w)
    (hB : B.M.StableOverAlgebraics) (k : ℕ)
local notation "P" => origin.power B k
local notation "J" => origin.joint B W k

/-- A stationary contribution on the power and all stationary
contributions on the slots can be combined into one system
after passing to the moving adjoint. -/
theorem finite_power_moving_transfer {z : B.X} (D : W.V.MonodromySplit B.smooth z)
    (C : WeightedVariation (P).M w) (hc : C.V.data.p (whole (P).X) = 0)
    (Y : Subvariety (P).X) (S : Set (P).X)
    (hf : ∀ A : WeightedVariation (P).M 0, A.V.data.p (whole (P).X) = 0 →
      (optimalPoints ((origin.joint B D.moving.weighted k).plus A).V Y ∩ S).Finite) :
    (optimalPoints ((J).plus C).V Y ∩ S).Finite := by
  let U := D.moving.weighted
  let L := origin.joint B U k
  let R := MovingField.adjoint C
  let K := pullback ((P).M.regular_const B.M z) D.fixed.weighted
  have hK : K.V.data.p (whole (P).X) = 0 := by
    refine (D.fixed.variation.pullback_period ((P).M.regular_const B.M z) B.smooth _).trans ?_
    exact le_antisymm ((D.fixed.variation.period_mono (le_whole _)).trans_eq D.zero) (Int.natCast_nonneg _)
  have hR : R.V.data.p (whole (P).X) = 0 := ((FrozenPower.adjoint_eq C).period _).symm.trans hc
  have hc' : (K.plus R).V.data.p (whole (P).X) = 0 :=
    (congrFun (ShortPower.period_plus_fixed (A := P) K R hR) _).trans hK
  have h := hf (K.plus R) hc'
  have hr := ((Preserves.joint (B := B) (U := W) D).on_power k).plus (FrozenPower.adjoint_eq C)
  rw [hr.optimal_eq Y]
  have he : (L.plus K).V.LocalHodgeRepresentation (origin.joint B D.joint k).V :=
    ConstantGain.joint_representation U D.fixed.weighted D.zero (.refl D.joint.V) origin k z
  have hg := MovingField.right L (K.plus R)
  have hh : (L.plus (K.plus R)).V.LocalHodgeRepresentation ((origin.joint B D.joint k).plus R).V :=
    representation_pair ((representation_pair (MovingField.left L (K.plus R))
      (hg.trans (MovingField.left K R))).trans he) (hg.trans (MovingField.right K R))
  exact h.subset fun _ hx => ⟨hh.optima_subset (P).smooth _ hx.1, hx.2⟩

include hB in
theorem finite_ternary_transcendental_slots (ht : HasTernaryIdeals (B := B) W.V) (hd : sdim (whole B.X) ≤ 1)
    (C : WeightedVariation (P).M w) (hc : C.V.data.p (whole (P).X) = 0)
    (Y : Subvariety (P).X) (hy : Chow.DefinedOverAlgebraics (P).M.chow (Y : Set (P).X)) :
    {x ∈ optimalPoints ((J).plus C).V Y | ∀ i, ¬ B.M.AlgebraicPoint (origin.slot B k i x)}.Finite := by
  obtain ⟨z, D, ht⟩ := ht
  exact B.finite_power_moving_transfer W k D C hc Y _ fun A hA =>
    origin.finite_transcendental_slots B D.moving.weighted origin_stable hB k (full_moving ht) hd A hA Y hy

end
end ZilberPink.Coordinates.ModelObj

namespace ZilberPink.Legendre.Factors
open Coordinates AffineLine ModelObj RankSections Fuchsian.SpinSquare.Dimension
noncomputable section

/-- On every arithmetic input of every Legendre power, any
stationary contribution produces only finitely many optimal
points with all Legendre parameters transcendental. -/
theorem finite_stationary_transcendental_slots (k : ℕ)
    (C : WeightedVariation (origin.power line k).M 1) (hc : C.V.data.p (whole (origin.power line k).X) = 0)
    (Y : Subvariety (origin.power line k).X)
    (hy : Chow.DefinedOverAlgebraics (origin.power line k).M.chow (Y : Set (origin.power line k).X)) :
    {x ∈ optimalPoints ((origin.joint line standard k).plus C).V Y |
      ∀ i, ¬ IsAlgebraic ℚ (coord (origin.slot line k i x))}.Finite := by
  let u := Classical.arbitrary line.X
  obtain ⟨D⟩ := standard.V.exists_monodromySplit_smooth line.smooth u
  have ht : SpinProduct.HasTernaryIdeals (B := line) standard.V :=
    ⟨u, D, TernaryIdeals.of_small (A := line) D (.inl (by change 2 ≤ 3; decide))⟩
  have h := line.finite_ternary_transcendental_slots standard stable_line k ht (sdim_whole twice).le C hc Y hy
  refine h.subset fun x hx => ⟨hx.1, fun i ha => hx.2 i ?_⟩
  exact (singleton_defined_iff stable_line _).mp ((stable_line.singleton_iff_algebraicPoint _).mpr ha)

end
end ZilberPink.Legendre.Factors
