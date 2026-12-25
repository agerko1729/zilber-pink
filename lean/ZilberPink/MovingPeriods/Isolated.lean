import ZilberPink.MovingPeriods.Stationary
import ZilberPink.MovingPeriods.Slicing

/-!
# Testing the conjecture without stationary summands

Density of optima after adjoining a frozen fiber forces density
for the moving system on a Cartesian power of the base. The principal level ensures
that the test variation and its power have neat monodromy.
-/

namespace ZilberPink.Coordinates.BKU

open Set ModelObj RankSections WeightedVariation
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)
local notation "E" => whole B.X

private theorem finite_of_nondensity
    (ih : ∀ Z < E, (optimalPoints V Z).Finite) (hn : ¬ Dense (optimalPoints V E)) :
    (optimalPoints V E).Finite := by
  letI := B.M.noetherian
  let D := closure (optimalPoints V E)
  have hc : IsClosed D := isClosed_closure
  have hl (Z : Subvariety B.X) (hz : Z ∈ inside D) : Z < E := by
    exact lt_iff_le_not_ge.mpr ⟨le_whole _, fun h => hn (fun x => hz (h (mem_univ x)))⟩
  refine ((finite_maximalMembers_inside hc).biUnion fun Z hz => ih Z (hl Z hz.1)).subset ?_
  intro x hx
  have hD : point x ∈ inside D := singleton_subset_iff.mpr (subset_closure hx)
  obtain ⟨Z, hZ, hxZ⟩ := exists_maximal_inside hc hD
  exact mem_iUnion₂.mpr ⟨Z, hZ, hxZ, fun T _ ht => hx.2 T (le_whole _) ht⟩

private theorem optimal_drop (hd : 0 < sdim E) (x : B.X) (hx : x ∈ optimalPoints V E) :
    point x ∈ excessive V E :=
  ⟨hx.1, hx.2 _ Subset.rfl (lt_of_le_of_ne hx.1 (ne_of_apply_ne sdim ((B.point_dim x).trans_lt hd).ne))⟩

theorem Conjecture.optima (h : Conjecture) : V.FiniteOptima := by
  have ht := zilberPink_iff_moving_generic_bound.mpr
    (analyticZilberPink_iff_moving.mp (conjecture_iff_analytic.mp h))
  exact (zilberPink_iff_numerical_nondensity.mp ht).finiteOptima B V

private theorem optimal_nondense (h : Conjecture) (hd : 0 < sdim E) :
    ¬ Dense (optimalPoints V E) := by
  obtain ⟨D, hD, hn, he⟩ := Variation.boundsDrops_of_finite (h.optima V _ (whole B.X).isClosed)
  intro hh
  refine hn.not_ge (fun x _ => closure_minimal ?_ hD (hh x))
  intro y hy
  exact he (point y) hy.1 (optimal_drop V hd y hy).2 rfl

/-- It suffices to rule out density of optimal points of the joint
variation on powers of exponent two more than the base dimension. -/
theorem conjecture_iff_moving_powers : Conjecture ↔
    ∀ (A : ModelObj) (W : WeightedVariation A.M 0) (x : A.X), ArithmeticSamples.Moving W x →
      (∀ y, ∀ e ∈ W.V.monodromyGroup y, e.Principal 4) →
      let k := (sdim (whole A.X)).toNat + 2
      ¬ Dense (optimalPoints (origin.joint A W k).V (whole (origin.power A k).X)) := by
  constructor
  · intro h A W x hw _ k
    have hm := JointMoving.power W hw (k := k) (by dsimp [k]; omega)
      (Classical.arbitrary (origin.power A k).X)
    exact optimal_nondense _ h hm.2.2.2.2.1
  intro h
  apply of_reciprocal_points
  intro A W z hw _ ih
  refine (finite_of_nondensity (W.V.frozenPair z) ih ?_).subset (fun _ hx => hx.1)
  intro hd
  obtain ⟨B', C', W', x, hm, hc, hd', hp, _, _, _⟩ :=
    NeatPower.exists_level (W.freeze z) W hw (ShortPower.period_freeze W z (whole A.X)) hd 4
  apply h B' W' x hm hp
  exact FrozenPower.neat_weight_zero W' C' x hm.1.orbitFromMonodromy
    (neatLevel_of_principal (.inr rfl) (hp x)) hc hd' _ (by omega)

/-- No fixed fiber or proper closed input occurs in this test. -/
theorem conjecture_iff_moving_points : Conjecture ↔
    ∀ (A : ModelObj) (W : WeightedVariation A.M 0) (x : A.X), ArithmeticSamples.Moving W x →
      (∀ y, ∀ e ∈ W.V.monodromyGroup y, e.Principal 4) →
      ¬ Dense (optimalPoints W.V (whole A.X)) := by
  refine ⟨fun h _ W _ hm _ => optimal_nondense W.V h hm.2.2.2.2.1, fun h => ?_⟩
  apply conjecture_iff_moving_powers.mpr
  intro A W _ hw hp k
  let x := Classical.arbitrary (origin.power A k).X
  exact h _ _ x (JointMoving.power W hw (by dsimp [k]; omega) x)
    (JointMoving.principal origin A W hp k)

end
end ZilberPink.Coordinates.BKU

/-!
## Deleting the closure of positive-dimensional drops

On the resulting open set every strict drop is an optimal singleton.
-/

namespace ZilberPink.Coordinates.SliceGain

open Set RankSections WeightedVariation
open private finite_off_closed_from from ZilberPink.GlobalCounts.Criterion
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)
local notation "E" => whole B.X
local notation "PosDrops" => locus (setOf (fun Z : Subvariety B.X => Z ∈ excessive V E ∧ 0 < sdim Z))

private theorem isolated_drop {x : B.X}
    (he : V.data.e (point x) < V.data.e E) (hx : x ∉ PosDrops) : x ∈ optimalPoints V E := by
  refine ⟨le_whole _, fun Z _ hz => he.trans_le (le_of_not_gt ?_)⟩
  intro ht
  have hp := (B.point_dim x).symm.trans_lt (sdim_strictMono B.smooth.1 hz)
  exact hx (mem_iUnion₂.mpr ⟨Z, ⟨⟨le_whole _, ht⟩, hp⟩, hz.le rfl⟩)

theorem excess_dimension (h : Dense (locus (excessive V E))) : 0 < sdim E := by
  obtain ⟨x, hx⟩ := h.nonempty
  obtain ⟨Z, hZ, hxZ⟩ := mem_iUnion₂.mp hx
  have hz := lt_of_le_of_ne hZ.1 (ne_of_apply_ne V.data.e hZ.2.ne)
  have hp : point x < E := lt_of_le_of_lt (singleton_subset_iff.mpr hxZ) hz
  exact (B.point_dim x).symm.trans_lt (sdim_strictMono B.smooth.1 hp)

private theorem dense_isolated (h : Dense (locus (excessive V E))) (hp : ¬ Dense PosDrops) :
    Dense (optimalPoints V E) := by
  refine (DensePartner.dense_sdiff h isClosed_closure (mt dense_iff_closure_eq.mpr hp)).mono ?_
  rintro x ⟨hx, hn⟩
  have hv : x ∉ PosDrops := fun hx => hn (subset_closure hx)
  obtain ⟨Z, hZ, hxZ⟩ := mem_iUnion₂.mp hx
  have he : point x = Z := by
    have hz : point x ≤ Z := singleton_subset_iff.mpr hxZ
    refine hz.eq_or_lt.resolve_right (fun ht => hv (mem_iUnion₂.mpr ⟨Z, ⟨hZ, ?_⟩, hxZ⟩))
    exact (B.point_dim x).symm.trans_lt (sdim_strictMono B.smooth.1 ht)
  exact isolated_drop V (he.symm ▸ hZ.2) hv

theorem open_test (W : WeightedVariation B.M 0) (hw : W.V.OrbitFromMonodromy)
    (h : Dense (locus (excessive W.V E)))
    (hp : ¬ Dense (locus {Z ∈ excessive W.V E | 0 < sdim Z})) :
    ∃ (A : ModelObj) (T : WeightedVariation A.M 0), sdim (whole A.X) = sdim E ∧
      T.V.OrbitFromMonodromy ∧ Dense (optimalPoints T.V (whole A.X)) ∧
      (∀ Z, 0 < sdim Z → T.V.data.e (whole A.X) ≤ T.V.data.e Z) := by
  let G := (closure (locus {Z ∈ excessive W.V E | 0 < sdim Z}))ᶜ
  have ho : IsOpen G := isClosed_closure.isOpen_compl
  have hn : G.Nonempty := nonempty_compl.mpr (mt dense_iff_closure_eq.mpr hp)
  let H := B.M.goodCoordinates E (Order.height E).toNat
  have hH : IsOpen H := B.M.isOpen_goodCoordinates _ _
  have he : ((G ∩ H) ∩ (E : Set B.X)).Nonempty := by
    rw [inter_comm]
    exact (whole B.X).isIrreducible.2 _ _ ho hH (by obtain ⟨x, hx⟩ := hn; exact ⟨x, mem_univ x, hx⟩)
      (inter_comm _ _ ▸ B.M.exists_goodCoordinates E)
  let F : HorizontalDimension.Patch B E := ⟨G ∩ H, ho.inter hH, he, fun _ hx => hx.1.2⟩
  let P := F.piece
  have hd : DenseRange P.val := dense_iff_closure_eq.mpr P.closure_range
  have hf : ∀ y, (P.val ⁻¹' {y}).Finite := fun y => (finite_singleton y).preimage P.embedding.injective.injOn
  refine ⟨P.B, pullback P.regular W, P.dimension_of_whole,
    NeatPower.orbit_pullback W.V hw P.regular hd,
    NeatPower.dense_optimal_pullback W.V P.regular hd hf (dense_isolated W.V h hp), ?_⟩
  intro Z hz
  change (W.V.pullback P.regular).data.e _ ≤ (W.V.pullback P.regular).data.e Z
  rw [P.defect_on_piece W.V (whole P.B.X), P.defect_on_piece W.V Z, P.regular.imageClosure_whole hd]
  apply le_of_not_gt
  intro he'
  obtain ⟨x, hx⟩ := Z.isIrreducible.1
  have hv : P.val x ∈ G := (P.range_val.subset (mem_range_self _)).1.1
  have ht := (P.regular.sdim_imageClosure_eq_of_injOn Z P.embedding.injective.injOn).symm ▸ hz
  exact hv (subset_closure (mem_iUnion₂.mpr ⟨_, ⟨⟨le_whole _, he'⟩, ht⟩, subset_closure (mem_image_of_mem _ hx)⟩))

/-- With no positive-dimensional strict drop, the arithmetic estimates
give finiteness without an induction hypothesis on closed inputs. -/
theorem arithmetic_nondense (hd : 0 < sdim E) (hn : ∀ Z, 0 < sdim Z → V.data.e E ≤ V.data.e Z)
    (hg : ConjugateCount.ConjugateDrop V E) (hb : ConjugateCount.DegreeEstimate V E) :
    ¬ Dense (optimalPoints V E) := by
  have he : ∀ x ∈ (E : Set B.X), x ∉ (∅ : Set B.X) →
      V.data.e (point x) < V.data.e E → x ∈ optimalPoints V E := by
    intro x _ _ hx
    exact ⟨le_whole _, fun Z _ hl =>
      hx.trans_le (hn Z ((B.point_dim x).symm.trans_lt (sdim_strictMono B.smooth.1 hl)))⟩
  have hf := finite_off_closed_from V Subset.rfl hg hb isClosed_empty he
  rw [diff_empty] at hf
  intro hh
  obtain ⟨x, _, hx⟩ := (V.domain_isGreatest E).1
  have hy := hf.isClosed.closure_subset (hh x)
  have ht := hy.2 _ Subset.rfl (lt_of_le_of_ne hy.1 (ne_of_apply_ne sdim ((B.point_dim x).trans_lt hd).ne))
  rw [Variation.source_defect_point, Variation.source_defect_sdim, hx] at ht
  omega

end
end ZilberPink.Coordinates.SliceGain

/-!
## Dense optimal points of a moving system at principal level four

Restrict to a smooth open with full period rank on every member.
When monodromy accounts for the whole orbit dimension, passing
to the moving adjoint preserves the ranks on this open. A change
of level preserves dimension, density of optimal points and the
absence of positive-dimensional excessive members.
-/

namespace ZilberPink.Coordinates.SliceGain

open Set RankSections WeightedVariation
open private BKU.full_piece from ZilberPink.MovingPeriods.Sections
noncomputable section

variable {B : ModelObj} (W : WeightedVariation B.M 0)
local notation "E" => whole B.X

private theorem no_excess_pullback {A : ModelObj} {f : A.X → B.X}
    (hf : A.M.RegularInCharts B.M f) (hd : DenseRange f) (hfin : ∀ y, (f ⁻¹' {y}).Finite)
    (hno : ∀ Z, 0 < sdim Z → W.V.data.e E ≤ W.V.data.e Z) :
    ∀ Z, 0 < sdim Z → (W.V.pullback hf).data.e (whole A.X) ≤ (W.V.pullback hf).data.e Z := by
  have he (Z : Subvariety A.X) : (W.V.pullback hf).data.e Z = W.V.data.e (hf.imageClosure Z) := by
    rw [Variation.source_defect_sdim, Variation.source_defect_sdim, (W.V.pullback_ranks hf B.smooth Z).2,
      hf.sdim_imageClosure_of_finite_fibers hfin Z]
  intro Z hZ
  rw [he, he, hf.imageClosure_whole hd]
  exact hno _ (by rwa [hf.sdim_imageClosure_of_finite_fibers hfin Z])

private theorem moving_adj (hw : W.V.OrbitFromMonodromy) (hd : 0 < sdim E)
    (hp : ∀ Y, W.V.data.p Y = sdim Y) (h : Dense (optimalPoints W.V E)) :
    ∃ (T : WeightedVariation B.M 0) (z : B.X), ArithmeticSamples.Moving T z ∧
      Dense (optimalPoints T.V E) ∧ T.V.data.e = W.V.data.e := by
  obtain ⟨z, hz⟩ := h.nonempty
  obtain ⟨D⟩ := W.V.exists_monodromySplit_smooth B.smooth z
  have hs := hz.2 E Subset.rfl (lt_of_le_of_ne hz.1 (ne_of_apply_ne sdim ((B.point_dim z).trans_lt hd).ne))
  rw [Variation.source_defect_point] at hs
  obtain ⟨hr, _, ha⟩ := ArithmeticSamples.ranks_of_drop D hs
  let T := D.moving.weighted
  have hm : ArithmeticSamples.Moving (B := B) T z :=
    ⟨D.fullLie, D.moving_rank_at, D.noMonodromyInvariants, hr, hd, ha,
      fun Y => (congrFun D.moving_period Y).trans (hp Y)⟩
  have ht : W.V.LocalHodgeRepresentation T.V := W.V.endSubsystem_representation B.smooth z D.moving
  have ho : T.V.data.a E = W.V.data.a E := D.orbitFromMonodromy_iff.mp hw
  have he : T.V.data.e = W.V.data.e := by
    funext Y
    have hi := ht.increment B.smooth (le_whole Y)
    have hl := ht.orbit_le Y
    rw [Variation.source_defect_sdim, Variation.source_defect_sdim]
    omega
  refine ⟨T, z, hm, ?_, he⟩
  unfold optimalPoints
  rw [he]
  exact h

theorem moving_test (hw : W.V.OrbitFromMonodromy) (hd : 0 < sdim E)
    (h : Dense (optimalPoints W.V E))
    (hno : ∀ Z, 0 < sdim Z → W.V.data.e E ≤ W.V.data.e Z) :
    ∃ (A : ModelObj) (V : WeightedVariation A.M 0) (z : A.X),
      sdim (whole A.X) = sdim E ∧ ArithmeticSamples.Moving V z ∧
      (∀ y, ∀ e ∈ V.V.monodromyGroup y, e.Principal 4) ∧ Dense (optimalPoints V.V (whole A.X)) ∧
      (∀ Z, 0 < sdim Z → V.V.data.e (whole A.X) ≤ V.V.data.e Z) := by
  obtain ⟨x, hx⟩ := h.nonempty
  have hr := relative_of_optimal hx
  have hb := CodimensionTest.relative_fiber W.V hr.1 hr.2
  rw [B.point_dim, W.V.period_point, sub_self] at hb
  obtain ⟨P, hP⟩ := BKU.full_piece W.V E ((W.V.period_le_sdim E).antisymm (sub_nonpos.mp hb))
  have hD : DenseRange P.val := dense_iff_closure_eq.mpr P.closure_range
  have hfin (y) : (P.val ⁻¹' {y}).Finite := (finite_singleton y).preimage P.embedding.injective.injOn
  obtain ⟨T, u, hT, ht, he⟩ := moving_adj (B := P.B) (pullback P.regular W)
    (NeatPower.orbit_pullback W.V hw P.regular hD) (P.dimension_of_whole.symm ▸ hd) hP
    (NeatPower.dense_optimal_pullback W.V P.regular hD hfin h)
  have hno' : ∀ Z, 0 < sdim Z → T.V.data.e (whole P.B.X) ≤ T.V.data.e Z := by
    rw [he]
    exact no_excess_pullback W P.regular hD hfin hno
  obtain ⟨A, f, hf, hfD, hF, hlevel, hdim⟩ := NeatPower.exists_principal (B := P.B) T.V 4
  let z := Classical.arbitrary A.X
  exact ⟨A, pullback hf T, z, hdim.trans P.dimension_of_whole,
    NeatPower.moving_pullback T hT hf hfD hF z, hlevel, NeatPower.dense_optimal_pullback T.V hf hfD hF ht,
    no_excess_pullback T hf hfD hF hno'⟩

end
end ZilberPink.Coordinates.SliceGain

/-!
## Arithmetic tests only on isolated drops of moving systems

Use induction on the dimension of a moving base with dense
defect drops. Either a cut reduces dimension, or we delete
the closure of all positive-dimensional drops. Powers are used
before this induction, never inside its dimension-decreasing step.
-/

namespace ZilberPink.Coordinates.BKU

open Set RankSections WeightedVariation ConjugateCount
noncomputable section

/-- No irreducible closed subset of positive dimension has
source defect strictly below that of the whole base. -/
def OnlyPointDrops {B : ModelObj} {r : ℕ} (V : Variation B.M r) : Prop :=
  ∀ Z, 0 < sdim Z → V.data.e (whole B.X) ≤ V.data.e Z

private theorem nondense_of_point_tests
    (h : ∀ (A : ModelObj) (W : WeightedVariation A.M 0) (x : A.X), ArithmeticSamples.Moving W x →
      (∀ y, ∀ e ∈ W.V.monodromyGroup y, e.Principal 4) → OnlyPointDrops W.V →
      ¬ Dense (optimalPoints W.V (whole A.X)))
    (n : ℕ) : ∀ (B : ModelObj) (W : WeightedVariation B.M 0),
      sdim (whole B.X) ≤ (n : ℤ) → W.V.OrbitFromMonodromy →
      ¬ Dense (locus (excessive W.V (whole B.X))) := by
  induction n with
  | zero =>
    intro B W hb _ hd
    exact (SliceGain.excess_dimension W.V hd).not_ge hb
  | succ n ih =>
    intro B W hb hw hd
    by_cases hp : Dense (locus {Z ∈ excessive W.V (whole B.X) | 0 < sdim Z})
    · obtain ⟨A, T, ht, hm, hh⟩ := SliceGain.smaller W hw hp
      exact ih A T (by omega) hm hh
    obtain ⟨A, T, ht, hm, hh, hn⟩ := SliceGain.open_test W hw hd hp
    obtain ⟨D, R, z, _, hR, hl, hD, ho⟩ :=
      SliceGain.moving_test T hm (ht.symm ▸ SliceGain.excess_dimension W.V hd) hh hn
    exact h D R z hR hl ho hD

/-- It suffices to exclude dense optimal points on whole smooth
bases having no positive-dimensional source defect drops. -/
theorem conjecture_iff_isolated_moving : Conjecture ↔
    ∀ (B : ModelObj) (W : WeightedVariation B.M 0) (z : B.X), ArithmeticSamples.Moving W z →
      (∀ y, ∀ e ∈ W.V.monodromyGroup y, e.Principal 4) → OnlyPointDrops W.V →
      ¬ Dense (optimalPoints W.V (whole B.X)) := by
  refine ⟨fun h B W z hw hp _ => conjecture_iff_moving_points.mp h B W z hw hp, fun h => ?_⟩
  apply conjecture_iff_moving_points.mpr
  intro B W z hw _ hd
  apply nondense_of_point_tests h (sdim (whole B.X)).toNat B W (by omega) hw.1.orbitFromMonodromy
  exact hd.mono (fun x hx => mem_iUnion₂.mpr ⟨point x, optimal_drop W.V hw.2.2.2.2.1 x hx, rfl⟩)

/-- Both estimates are on the whole base, with full period rank
on every subvariety, at principal level four. There is no stationary
summand and every strict drop is a point. Neither estimate is
supplied by this equivalence. -/
theorem conjecture_iff_isolated_moving_arithmetic : Conjecture ↔
    ∀ (B : ModelObj) (W : WeightedVariation B.M 0) (z : B.X), ArithmeticSamples.Moving W z →
      (∀ y, ∀ e ∈ W.V.monodromyGroup y, e.Principal 4) → OnlyPointDrops W.V →
      ConjugateDrop W.V (whole B.X) ∧ DegreeEstimate W.V (whole B.X) := by
  constructor
  · intro h B W z hw _ _
    exact (finiteOptima_iff_conjugate_degree W.V).mp (h.optima W.V)
      (whole B.X) hw.2.2.2.2.1 (hw.2.2.2.2.2.2 _)
  intro h
  apply conjecture_iff_isolated_moving.mpr
  intro B W z hw hp hn
  obtain ⟨hg, hb⟩ := h B W z hw hp hn
  exact SliceGain.arithmetic_nondense W.V hw.2.2.2.2.1 hn hg hb

end
end ZilberPink.Coordinates.BKU

namespace ZilberPink.Coordinates.BKU
open ModelObj OwnEnvelope
noncomputable section

/-- The power and isolated tests apply to different bases.
On an ordinary joint power the diagonal has smaller source defect. -/
theorem power_not_onlyPointDrops {B : ModelObj} (W : WeightedVariation B.M 0) {z : B.X}
    (hw : ArithmeticSamples.Moving W z) {k : ℕ} (hk : 2 ≤ k) :
    ¬ OnlyPointDrops (origin.joint B W k).V := by
  intro hn
  let A := origin.power B k
  let J := (origin.joint B W k).V
  let f := diagonal_regular B k
  let D := f.imageClosure (whole B.X)
  have hi : Function.Injective (diagonal B k) :=
    (show Function.LeftInverse (origin.slot B k ⟨0, by omega⟩) (diagonal B k) from slot_diagonal _ _).injective
  have hd : sdim D = sdim (whole B.X) := f.sdim_imageClosure_eq_of_injOn _ hi.injOn
  have ha : J.data.a D ≤ W.V.data.a (whole B.X) :=
    (J.pullback_ranks f A.smooth _).2.symm.trans_le ((represents_diagonal W k).orbit_le _)
  have hb := hn D (hd.symm ▸ hw.2.2.2.2.1)
  rw [Variation.source_defect_sdim, Variation.source_defect_sdim, hd, origin.dim_power,
    origin_dimension, zero_add, JointMoving.ambient _ _ _ hw.1.orbitFromMonodromy, ← mul_sub] at hb
  have he := mul_lt_mul_of_pos_right (show (1 : ℤ) < k by omega) (sub_pos.mpr hw.2.2.2.2.2.1)
  rw [one_mul] at he
  exact he.not_ge (hb.trans (sub_le_sub_right ha _))

end
end ZilberPink.Coordinates.BKU
