import ZilberPink.TernaryHeight.Generic
import ZilberPink.BKUBalanceFiber
import ZilberPink.BKUAnchorArithmeticBound

/-!
# Arithmetic envelopes and denominator bounds on complex inputs
-/

/-!
## Denominators on arbitrary complex inputs

When special subvarieties descend, enlarging an irreducible
input to its arithmetic envelope preserves the least clearing
denominator. The resulting height comparison depends on the
equations of the envelope or any other arithmetic enlargement
preserving the orbit dimension.
-/

namespace ZilberPink.Coordinates.RationalAdvance

open Set ModelObj WeightedVariation
noncomputable section
variable {A B : ModelObj} {w : ℤ} {r : ℕ} (V : Variation A.M r)
    (ha : A.M.StableOverAlgebraics)

theorem denominator_eq_of_same_orbit {Y Z : Subvariety A.X} (hle : Y ≤ Z) (he : V.data.a Y = V.data.a Z) :
    lieDenominator V Y = lieDenominator V Z := by
  have hg := (V.domain_eq_iff_group_eq_smooth A.smooth hle).mp he
  obtain ⟨x, hx, hm, P, _⟩ := lieDenominator_spec V Y
  exact (least_at_max V hx hm P).unique (least_at_max V (hle hx) (hm.trans hg) P)

theorem denominator_envelope (hs : V.ArithmeticSpecials) (Y : Subvariety A.X) :
    lieDenominator V (ha.envelope Y) = lieDenominator V Y :=
  (denominator_eq_of_same_orbit V (ha.le_envelope Y) (hs.domain_envelope ha Y).symm).symm

theorem envelope_bound_iff (hs : V.ArithmeticSpecials) :
    V.HasHeightComparison ↔
      ∃ N : ℕ, ∀ Y : Subvariety A.X, lieDenominator V Y ≤ (2 + A.M.chartCost (ha.envelope Y))^N := by
  rw [heightComparison_iff V ha]
  constructor
  · rintro ⟨N, h⟩
    exact ⟨N, fun Y => (denominator_envelope V ha hs Y).ge.trans (h _ (ha.envelope_defined Y))⟩
  rintro ⟨N, h⟩
  refine ⟨N, fun Y hY => ?_⟩
  simpa only [(ha.envelope_eq_iff _).mpr hY] using h Y

include ha in
/-- The complex input can be replaced by any arithmetic enlargement
with the same orbit dimension, including its special closure. -/
theorem bound_of_arithmetic_enlargement (hh : V.HasHeightComparison) :
    ∃ N : ℕ, ∀ Y Z : Subvariety A.X, Y ≤ Z → V.data.a Y = V.data.a Z →
      Chow.DefinedOverAlgebraics A.M.chow (Z : Set A.X) → lieDenominator V Y ≤ (2 + A.M.chartCost Z)^N := by
  obtain ⟨N, h⟩ := (heightComparison_iff V ha).mp hh
  exact ⟨N, fun Y Z hle he hZ => (denominator_eq_of_same_orbit V hle he).le.trans (h Z hZ)⟩

variable {U : WeightedVariation A.M w} {T : WeightedVariation B.M w}
    (hb : B.M.StableOverAlgebraics)

theorem pullbacks_envelope_bound (h : A.ArithmeticPullbacks U ha B T)
    (hs : PairDrop.SquareSpecials U) (hh : A.HeightPowers U) :
    ∃ N : ℕ, ∀ Y : Subvariety B.X, lieDenominator T.V Y ≤ (2 + B.M.chartCost (hb.envelope Y))^N := by
  have ht : T.V.ArithmeticSpecials (B := B) := by
    obtain ⟨L, rfl, hL⟩ := h hb
    apply PairDrop.list_arithmetic U ha hb hs
    intro W hW
    obtain ⟨f, hf, he, hσ⟩ := hL W hW
    exact ⟨f, hf, hσ, he.symm⟩
  exact (envelope_bound_iff T.V hb ht).mp (h.heightComparison hb hh)

end
end ZilberPink.Coordinates.RationalAdvance

/-!
## Arithmetic descent and envelope bounds on stable bases

Rational ternary ideals with isotropic polarizations suffice for
the moving adjoint. The descent argument for the original assumes full
monodromy orbit dimension. The polynomial denominator estimate
for the original system uses the stronger equality of Lie algebras.
-/

namespace ZilberPink.Coordinates.TernaryHeight

open Set WeightedVariation ModelObj RationalAdvance Fuchsian.SpinSquare.Dimension
noncomputable section
variable {A B : ModelObj} (ha : A.M.StableOverAlgebraics)
    {U : WeightedVariation A.M 0} {x : A.X}
    (hx : U.V.pointOrbitRank x = U.V.data.a (whole A.X)) (hs : SplitFiber (A := A) U x)
    (hm : U.V.OrbitFromMonodromy)

include ha hx hs hm

theorem generic_split_square : PairDrop.SquareSpecials U :=
  (generic_split_matched hx hs).square_specials ha hm

/-- The exponent is uniform over all irreducible complex inputs
of the given sum of equivariant pullbacks. -/
theorem generic_split_pullbacks {T : WeightedVariation B.M 0} (hb : B.M.StableOverAlgebraics)
    (ht : A.ArithmeticPullbacks U ha B T) :
    ∃ N : ℕ, ∀ Y : Subvariety B.X, lieDenominator T.V Y ≤ (2 + B.M.chartCost (hb.envelope Y))^N :=
  pullbacks_envelope_bound ha hb ht (generic_split_square ha hx hs hm) (generic_split_height_powers hx hs ha)

omit hx hs hm
variable {r : ℕ} {V : Variation A.M r} {z : A.X} (D : V.MonodromySplit A.smooth z)
    (h : TernaryIdeals D) (hi : NullIdeals D)
include h hi

theorem moving_split_square : PairDrop.SquareSpecials (B := A) D.moving.weighted := by
  obtain ⟨x, _, hx⟩ := (D.moving.variation.domain_isGreatest (whole A.X)).1
  exact generic_split_square (U := D.moving.weighted) ha hx (h.splitFiber hi x)
    D.fullLie.orbitFromMonodromy

theorem moving_split_specials : D.moving.variation.ArithmeticSpecials (B := A) := by
  obtain ⟨x, _, hx⟩ := (D.moving.variation.domain_isGreatest (whole A.X)).1
  exact (generic_split_matched (U := D.moving.weighted) hx (h.splitFiber hi x)).arithmetic ha
    D.fullLie.orbitFromMonodromy

omit ha h hi in
private theorem preserves_moving (hf : V.OrbitFromMonodromy) :
    SpinSweep.Preserves (B := A) V.asWeighted D.moving.weighted := by
  have hq := V.endSubsystem_representation A.smooth z D.moving
  refine ⟨hq, fun Y => ?_⟩
  change V.data.a Y = D.moving.variation.data.a Y
  have he := D.orbitFromMonodromy_iff.mp hf
  have hu := hq.orbit_le Y
  have hl := hq.increment A.smooth (le_whole Y)
  omega

theorem split_specials (hf : V.OrbitFromMonodromy) : V.ArithmeticSpecials (B := A) :=
  (preserves_moving D hf).specials (moving_split_specials ha D h hi)

theorem split_square_specials (hf : V.OrbitFromMonodromy) :
    PairDrop.SquareSpecials (B := A) V.asWeighted :=
  (preserves_moving D hf).square_specials (moving_split_square ha D h hi)

theorem split_power_specials (hf : V.OrbitFromMonodromy)
    (B : ModelObj) (hb : B.M.StableOverAlgebraics) (n : ℕ) :
    (B.joint A V.asWeighted n).V.ArithmeticSpecials (B := B.power A n) :=
  PairDrop.power_arithmetic _ ha (split_square_specials ha D h hi hf) B hb n

theorem full_split_envelope_bound (hf : V.FullMonodromyLie A.smooth z) :
    ∃ N : ℕ, ∀ Y : Subvariety A.X, lieDenominator V Y ≤ (2 + A.M.chartCost (ha.envelope Y))^N :=
  pullbacks_envelope_bound ha ha (ArithmeticPullbacks.id ha V.asWeighted)
    (split_square_specials ha D h hi hf.orbitFromMonodromy) (full_split_height_powers ha D h hi hf)

theorem full_split_power_envelope_bound (hf : V.FullMonodromyLie A.smooth z)
    (B : ModelObj) (hb : B.M.StableOverAlgebraics) (n : ℕ) :
    ∃ N : ℕ, ∀ Y : Subvariety (B.power A n).X, lieDenominator (B.joint A V.asWeighted n).V Y ≤
      (2 + (B.power A n).M.chartCost ((B.power_stable A hb ha n).envelope Y))^N :=
  pullbacks_envelope_bound ha (B.power_stable A hb ha n) ((ArithmeticPullbacks.id ha V.asWeighted).joint hb ha n)
    (split_square_specials ha D h hi hf.orbitFromMonodromy) (full_split_height_powers ha D h hi hf)

/-- No arithmetic envelope residuals occur even for a larger
system if its extra orbit dimension fits in the period gap. -/
theorem split_residual_empty {s : ℕ} {W : Variation A.M s}
    (hf : V.OrbitFromMonodromy) (hq : W.LocalHodgeRepresentation V) (Y : Subvariety A.X)
    (hg : W.data.a Y - V.data.a Y ≤ max 1 (sdim (ha.envelope Y) - V.data.p (ha.envelope Y))) :
    W.residualDrops ha Y = ∅ :=
  hq.residual_empty_of_period_gap ha (split_specials ha D h hi hf) hg

end
end ZilberPink.Coordinates.TernaryHeight

/-!
## Descent for invariant or isotropic moving ideals

Invariant rational ternary ideals give sources of full period
dimension, without a rational null vector assumption. They
can also occur in the same list as systems whose isotropic
ideals are permuted by monodromy.
-/

namespace ZilberPink.Coordinates.TernaryHeight

open Set WeightedVariation ModelObj SpinSweep Fuchsian.SpinSquare.Dimension
noncomputable section
variable {A : ModelObj} (ha : A.M.StableOverAlgebraics) {r : ℕ} {V : Variation A.M r} {z : A.X}
    (D : V.MonodromySplit A.smooth z)

def InvariantIdeals : Prop :=
  ∀ J : LieIdeal ℂ (D.movingLie ℂ), IsAtom J →
    ∀ g ∈ D.moving.variation.monodromyGroup z, MapsTo g.l.mulVec (D.idealCoordinates J) (D.idealCoordinates J)

theorem invariant_of_neat (h : NeatLevel (D.moving.variation.monodromyGroup z)) :
    InvariantIdeals D :=
  fun J hJ => D.preserves_ideal_of_neat J hJ h

theorem invariant_of_unipotent (h : D.moving.variation.UnipotentGenerators z) :
    InvariantIdeals D :=
  fun J hJ => D.preserves_ideal_of_unipotent_generators J hJ h

theorem invariant_ternary_filling (h : TernaryIdeals D) (hi : InvariantIdeals D) :
    FillingSource (B := A) ha D.moving.weighted := by
  obtain ⟨L, hL, _, hq⟩ := FlagJets.Recenter.moving_sum_of_ideals (B := A) D h hi
  have he : FillingSource (B := A) ha (sum L) := by
    apply FillingSource.list
    rintro ⟨s, T, hw⟩ ht
    obtain ⟨hs, hp⟩ := hL _ ht
    change s = 3 at hs
    subst s
    change 0 < T.data.p (whole A.X) at hp
    have hu := T.domain_le_one_three (whole A.X)
    apply FillingSource.self
    change T.data.a (whole A.X) ≤ T.data.p (whole A.X)
    omega
  obtain ⟨B, hb, U, f, hf, hu, he, hr⟩ := he
  exact ⟨B, hb, U, f, hf, hu, he, hr.trans hq.representation⟩

/-- An orbit-preserving comparison to one system admitting
a source of full period dimension. -/
def MovingComparison {w : ℤ} (T : WeightedVariation A.M w) : Prop :=
  ∃ U : WeightedVariation A.M 0, Preserves (B := A) T U ∧
    U.V.OrbitFromMonodromy ∧ MatchedSource (A := A) U

variable {w : ℤ} {T : WeightedVariation A.M w}

include ha in
theorem MovingComparison.of_ideals (D : T.V.MonodromySplit A.smooth z)
    (hf : T.V.OrbitFromMonodromy) (h : TernaryIdeals D)
    (hi : NullIdeals D ∨ InvariantIdeals D) : MovingComparison (A := A) T := by
  let hq := T.V.endSubsystem_representation A.smooth z D.moving
  have he : Preserves (B := A) T D.moving.weighted := ⟨hq, (preserves_moving D hf).orbit⟩
  refine ⟨D.moving.weighted, he, D.fullLie.orbitFromMonodromy, ?_⟩
  rcases hi with hi | hi
  · obtain ⟨x, _, hx⟩ := (D.moving.variation.domain_isGreatest (whole A.X)).1
    exact generic_split_matched (U := D.moving.weighted) hx (h.splitFiber hi x)
  exact (invariant_ternary_filling ha D h hi).matched

theorem MovingComparison.list (L : List (WeightedVariation A.M w))
    (h : ∀ T ∈ L, MovingComparison (A := A) T) : MovingComparison (A := A) (sum L) := by
  induction L with
  | nil =>
    let U := empty A.M 0
    have hp : Preserves (B := A) (empty A.M w) U :=
      Preserves.of_both (representation_empty _ _) (representation_empty _ _)
    exact ⟨U, hp, sum_orbitFromMonodromy (B := A) (w := 0) [] (by simp),
      MatchedSource.list (A := A) (w := 0) [] (by simp)⟩
  | cons T L ih =>
    obtain ⟨U, he, hm, hu⟩ := h T (List.mem_cons_self ..)
    obtain ⟨W, hf, hn, hw⟩ := ih (fun S hs => h S (List.mem_cons_of_mem _ hs))
    exact ⟨U.plus W, he.plus hf, hm.directSum hn (U.weight.trans W.weight.symm), hu.plus hw⟩

include ha in
theorem MovingComparison.square (h : MovingComparison (A := A) T) :
    PairDrop.SquareSpecials (B := A) T := by
  obtain ⟨U, he, hm, hu⟩ := h
  exact he.square_specials (hu.square_specials ha hm)

include ha in
theorem moving_list_power_specials (L : List (WeightedVariation A.M w))
    (h : ∀ T ∈ L, MovingComparison (A := A) T) (B : ModelObj) (hb : B.M.StableOverAlgebraics) (n : ℕ) :
    (B.joint A (sum L) n).V.ArithmeticSpecials (B := B.power A n) :=
  PairDrop.power_arithmetic _ ha ((MovingComparison.list L h).square ha) B hb n

end
end ZilberPink.Coordinates.TernaryHeight

/-!
## The chart cost needed to witness an orbit drop

With arithmetic special subvarieties, uniform pair bounds on any
subset of an input are equivalent to a bounded cost for arithmetic
subvarieties witnessing just one orbit drop on its envelope. Height
comparison makes one direction polynomial and uniform in the input.
-/

namespace ZilberPink.Coordinates.PairProjector

open Set WeightedVariation RationalAdvance
noncomputable section
variable {A : ModelObj} {w : ℤ} (ha : A.M.StableOverAlgebraics)
    (L : List (WeightedVariation A.M w)) (Y : Subvariety A.X)

/-- The auxiliary arithmetic subvariety need not be an optimum,
have smaller defect, or determine the point group. -/
def ArithmeticWitness (x : A.X) (b : ℕ) : Prop :=
  ∃ Z ≤ ha.envelope Y, Chow.DefinedOverAlgebraics A.M.chow (Z : Set A.X) ∧
    x ∈ (Z : Set A.X) ∧ (sum L).V.data.a Z < (sum L).V.data.a (ha.envelope Y) ∧ A.M.chartCost Z ≤ b

theorem bound_of_arithmetic_witnesses {S : Set A.X} (hS : S ⊆ Y) {b : ℕ}
    (h : ∀ x ∈ S, ArithmeticWitness ha L Y x b) : Bound (B := A) L Y S := by
  let F := {Z ∈ A.M.chartBounded b | (sum L).V.data.a Z < (sum L).V.data.a (ha.envelope Y)}
  have hf : F.Finite := (A.M.chartBounded_finite b).subset (fun _ hz => hz.1)
  have hb : Bound (B := A) L Y (⋃ Z ∈ F, (Y : Set A.X) ∩ (Z : Set A.X)) :=
    Bound.biUnion hf fun Z hZ => bound_inter_arithmetic ha L Y (ha.defined_of_chartBounded hZ.1) hZ.2
  refine hb.subset fun x hx => ?_
  obtain ⟨Z, _, hz, hxZ, hr, hc⟩ := h x hx
  exact mem_iUnion₂.mpr ⟨Z, ⟨(A.M.chartCost_le_iff hz b).mp hc, hr⟩, hS hx, hxZ⟩

/-- Every component of the closure loses orbit dimension, even
when the witnessing pair and projector both vary with the point. -/
theorem Bound.component_drop {S : Set A.X} (h : Bound (B := A) L Y S) (hS : S ⊆ Y)
    {Z : Subvariety A.X} (hZ : Z ∈ maximalMembers (inside (closure S))) :
    (sum L).V.data.a Z < (sum L).V.data.a Y := by
  have hle : Z ≤ Y := hZ.1.trans (closure_minimal hS Y.isClosed)
  refine lt_of_le_of_ne ((sum L).V.domain_mono hle) fun he => ?_
  have hp := (PairDrop.eq_iff (B := A) L hle).mp he
  obtain ⟨N, hN⟩ := h
  have hb : Bound (B := A) L Z (S ∩ (Z : Set A.X)) := by
    refine ⟨N, fun x hx => ?_⟩
    obtain ⟨U, hU, W, hW, hw⟩ := hN x hx.1
    rw [← hp U hU W hW] at hw
    exact ⟨U, hU, W, hW, hw⟩
  exact hb.nonDense inter_subset_right (GenericSlice.dense_in_component (A := A) hZ)

variable (hs : (sum L).V.ArithmeticSpecials (B := A))
include hs

theorem bound_iff_arithmetic_witnesses {S : Set A.X} (hS : S ⊆ Y) :
    Bound (B := A) L Y S ↔ ∃ b, ∀ x ∈ S, ArithmeticWitness ha L Y x b := by
  letI := A.M.t1
  letI := A.M.noetherian
  refine ⟨fun h => ?_, fun ⟨_, hb⟩ => bound_of_arithmetic_witnesses ha L Y hS hb⟩
  let F := maximalMembers (inside (closure S))
  have hf : F.Finite := finite_maximalMembers_inside isClosed_closure
  obtain ⟨b, hb⟩ := (hf.image (fun Z => A.M.chartCost (ha.envelope Z))).bddAbove
  refine ⟨b, fun x hx => ?_⟩
  obtain ⟨Z, hZ, hz⟩ := exists_maximal_inside isClosed_closure
    (show (point x : Set A.X) ⊆ closure S from singleton_subset_iff.mpr (subset_closure hx))
  have hle : Z ≤ Y := hZ.1.trans (closure_minimal hS Y.isClosed)
  refine ⟨ha.envelope Z, ha.envelope_le (ha.envelope_defined Y) (hle.trans (ha.le_envelope Y)),
    ha.envelope_defined Z, ha.le_envelope _ (hz (mem_singleton x)), ?_, hb ⟨Z, hZ, rfl⟩⟩
  rw [hs.domain_envelope ha, hs.domain_envelope ha]
  exact Bound.component_drop L Y h hS hZ

/-- The exponent is independent of both the input and the
auxiliary arithmetic subvariety. -/
theorem polynomial_pair_witness (hh : (sum L).V.HasHeightComparison) :
    ∃ N : ℕ, ∀ (Y : Subvariety A.X) (x : A.X) (b : ℕ), ArithmeticWitness ha L Y x b →
      Witness (B := A) L Y x ((2 + b)^N) := by
  classical
  let I := ↥L.toFinset
  have h (i : I × I) : ∃ n : ℕ, ∀ Z : Subvariety A.X, Chow.DefinedOverAlgebraics A.M.chow (Z : Set A.X) →
      lieDenominator (i.1.val.plus i.2.val).V Z ≤ (2 + A.M.chartCost Z)^n := by
    have hp := PairDrop.pair_representation (B := A) L (List.mem_toFinset.mp i.1.property)
      (List.mem_toFinset.mp i.2.property)
    exact (heightComparison_iff _ ha).mp (hp.heightComparison A.smooth ha hh)
  choose n hn using h
  obtain ⟨N, hN⟩ := (finite_range n).bddAbove
  refine ⟨N, ?_⟩
  rintro Y x b ⟨Z, hZ, hz, hx, hr, hb⟩
  obtain ⟨U, hU, W, hW, hd⟩ := (PairDrop.lt_iff (B := A) L hZ).mp hr
  have hu := hs.representation (PairDrop.pair_representation L hU hW)
  rw [hu.domain_envelope ha] at hd
  let i : I × I := ⟨⟨U, List.mem_toFinset.mpr hU⟩, ⟨W, List.mem_toFinset.mpr hW⟩⟩
  have he : lieDenominator (U.plus W).V Z ≤ (2 + b)^N :=
    ((hn i Z hz).trans (Nat.pow_le_pow_left (Nat.add_le_add_left hb 2) _)).trans
      (Nat.pow_le_pow_right (by omega) (hN (mem_range_self i)))
  exact ⟨U, hU, W, hW, (cert (U.plus W).V hx).mono he (by omega)⟩

omit hs
open TernaryHeight Fuchsian.SpinSquare.Dimension

theorem split_polynomial_witness (K : List (WeightedVariation A.M 0))
    {z : A.X} (hm : (sum K).V.OrbitFromMonodromy)
    (hz : (sum K).V.pointOrbitRank z = (sum K).V.data.a (whole A.X))
    (ht : SplitFiber (A := A) (sum K) z) :
    ∃ N : ℕ, ∀ (Y : Subvariety A.X) (x : A.X) (b : ℕ), ArithmeticWitness ha K Y x b →
      Witness (B := A) K Y x ((2 + b)^N) :=
  polynomial_pair_witness ha K ((generic_split_matched hz ht).arithmetic ha hm)
    (split_height ha (split_of_generic hz ht))

end
end ZilberPink.Coordinates.PairProjector
