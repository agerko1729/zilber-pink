import ZilberPink.Geometric.Families
import ZilberPink.FrozenPowerPeriod
import ZilberPink.Isolation.Projections
import ZilberPink.PairDropField
import ZilberPink.ProjectiveDensity
import ZilberPink.OrbitLoss.Estimates

/-!
# A finite reduction to period dimension zero on one base

Retain the fixed part of the adjoint variation when projecting to
the factors contracted on an optimum. This preserves every increment
of Hodge orbit dimension on enlarging the optimum. On a common open
set the resulting finite list of representations detects the full
atypical locus. This open set avoids singular period values.

Testing on smooth pieces of every irreducible input gives a
criterion for finiteness of source optima. Universally, non-density
of the specified period-zero loci is equivalent to the full conjecture.
The non-density assertion remains open in this library.
-/

namespace ZilberPink.Coordinates
open Set RankSections WeightedVariation
noncomputable section

variable {B : ModelObj} {r s : ℕ}
local notation "M" => WeightedVariation B.M 0
local notation "b" => whole B.X

namespace WeightedVariation

/-- The fixed part of the adjoint split accounts for all stationary
orbit dimension. No marked fiber or neatness is needed. -/
private theorem exists_stationary_rank {w : ℤ} (V : WeightedVariation B.M w) (x : B.X) :
    ∃ C : WeightedVariation B.M 0, V.V.LocalHodgeRepresentation C.V ∧
      C.V.data.p (whole B.X) = 0 ∧
      V.V.data.a (whole B.X) ≤ C.V.data.a (whole B.X) + V.V.monodromyOrbitRank x := by
  obtain ⟨D⟩ := V.V.exists_monodromySplit_smooth B.smooth x
  let U := D.moving.weighted
  let C := D.fixed.weighted
  have h := SpinSweep.Preserves.joint (B := B) (U := V) D
  refine ⟨C, h.represents.trans (MovingField.right U C), D.zero, ?_⟩
  rw [h.orbit, D.orbitRank_at x, add_comm]
  exact U.V.directSum_domain_le C.V (U.weight.trans C.weight.symm) _

variable {w : ℤ}

/-- A constant-period summand contributes its whole orbit dimension
in addition to the moving rank of the other summand. -/
private theorem stationary_add_moving (U V : WeightedVariation B.M w) (z : B.X)
    (hp : U.V.data.p (whole B.X) = 0) :
    U.V.data.a (whole B.X) + V.V.monodromyOrbitRank z ≤ (U.plus V).V.data.a (whole B.X) := by
  let J := U.plus V
  have h₀ : U.V.monodromyOrbitRank z = 0 := by
    have he : lieSpace (U.V.rational_algebraicMonodromy z) = ⊥ :=
      Submodule.finrank_eq_zero.mp (U.V.monodromyDimension_zero_of_period_zero z hp)
    exact Filtered.rank_eq_zero_of_le (he.le.trans bot_le)
  have hl : U.V.data.a (whole B.X) - U.V.monodromyOrbitRank z ≤
      J.V.data.a (whole B.X) - J.V.monodromyOrbitRank z := by
    rw [J.V.domain_eq_monodromy_add_centralizer z]
    change _ ≤ J.V.monodromyOrbitRank z + _ - J.V.monodromyOrbitRank z
    rw [add_sub_cancel_left]
    exact JointCentralizer.lower U.V V.V (U.weight.trans V.weight.symm) z
  have hr : V.V.monodromyOrbitRank z ≤ J.V.monodromyOrbitRank z :=
    (MovingField.right U V).monodromy_rank_le z
  change _ ≤ J.V.data.a (whole B.X)
  omega

/-- Suppose `C` retains the stationary part of the generic orbit and
`U` accounts for the loss of monodromy rank at a member it contracts.
On every enlargement the difference in orbit dimensions is then
exactly the monodromy orbit rank on that member. -/
theorem stationary_interval (V C U : WeightedVariation B.M 0)
    (hf : V.V.LocalHodgeRepresentation C.V) (h : V.V.LocalHodgeRepresentation U.V)
    (z : B.X) (hC : C.V.data.p (whole B.X) = 0)
    (ha : V.V.data.a (whole B.X) ≤ C.V.data.a (whole B.X) + V.V.monodromyOrbitRank z)
    (W : Subvariety B.X) (hp : U.V.data.p W = 0)
    (hm : V.V.monodromyOrbitRank z = V.V.restrictedMonodromyRank W + U.V.monodromyOrbitRank z)
    {Y : Subvariety B.X} (hle : W ≤ Y) :
    V.V.data.a Y = (C.plus U).V.data.a Y + V.V.restrictedMonodromyRank W := by
  let R := C.plus U
  have hR : V.V.LocalHodgeRepresentation R.V := representation_pair hf h
  have hJ : V.V.LocalHodgeRepresentation (R.plus V).V := representation_pair hR (.refl _)
  have hw := hJ.orbit_le W
  have hb : C.V.data.a (whole B.X) + U.V.monodromyOrbitRank z ≤ R.V.data.a (whole B.X) :=
    stationary_add_moving C U z hC
  have hP : R.V.data.p W = 0 := (congrFun (ShortPower.period_fixed_plus U C hC) W).trans hp
  let P := AnchorSpread.piece B W
  let x := Classical.arbitrary P.B.X
  have he : (R.V.pullback P.regular).data.p (whole P.B.X) = 0 := by
    rwa [R.V.pullback_period P.regular B.smooth _, P.image_of_whole]
  have hl : (R.V.pullback P.regular).data.a (whole P.B.X) + V.V.restrictedMonodromyRank W ≤
      ((R.plus V).V.pullback P.regular).data.a (whole P.B.X) :=
    stationary_add_moving (B := P.B) (pullback P.regular R) (pullback P.regular V) x he
  rw [(R.V.pullback_ranks P.regular B.smooth _).2,
    ((R.plus V).V.pullback_ranks P.regular B.smooth _).2, P.image_of_whole] at hl
  have ht := hR.increment B.smooth (le_whole Y)
  have hy := hR.increment B.smooth hle
  change _ = R.V.data.a Y + _
  omega

end WeightedVariation

private theorem excessive_of_numerical {V : Variation B.M r} {W : Subvariety B.X}
    (hw : W ∈ V.data.numerical) : W ∈ excessive V b := by
  refine ⟨le_whole W, ?_⟩
  have hf := (V.data_bounds B.smooth).fiber_le hw.1 (le_whole W)
  have hh := hw.2
  change V.data.δ W < V.data.δ b at hh
  unfold Data.δ at hh
  unfold Data.e
  omega

/-- Maximal among *all* numerically atypical special members, with
constant periods and the dimension of a generic period fiber. -/
def Variation.expectedZeroMaxima (V : Variation B.M r) : Set (Subvariety B.X) :=
  {W ∈ maximalMembers V.data.numerical | V.data.p W = 0 ∧ sdim W = sdim b - V.data.p b}

namespace HorizontalDimension

variable {V U : WeightedVariation B.M 0} {W : Subvariety B.X}

/-- Exact loss on the interval preserves maximality of a source drop.
Expected fiber dimension then makes the member numerically atypical. -/
theorem maximal_of_increments (hW : W ∈ maximalMembers (excessive V.V b))
    (hp : U.V.data.p W = 0) (hd : sdim W = sdim b - U.V.data.p b)
    (ha : ∀ T, W ≤ T → U.V.data.a T - U.V.data.a W = V.V.data.a T - V.V.data.a W) :
    W ∈ U.V.expectedZeroMaxima (B := B) := by
  have he (T) (ht : W ≤ T) : U.V.data.e T - U.V.data.e W = V.V.data.e T - V.V.data.e W := by
    have hi := ha T ht
    simp only [Variation.source_defect_sdim]
    omega
  have hb := he b (le_whole W)
  have hl : U.V.data.e W < U.V.data.e b := by have h := hW.1.2; omega
  have hU : W ∈ maximalMembers (excessive U.V b) := by
    refine ⟨⟨le_whole W, hl⟩, fun T ht hwt => hW.2 T ⟨le_whole T, ?_⟩ hwt⟩
    have hi := he T hwt.le
    have hh := ht.2
    omega
  have hs := relative_of_optimal (optimal_of_excessive hU)
  rw [relative_whole] at hs
  refine ⟨⟨⟨hs, ?_⟩, ?_⟩, hp, hd⟩
  · change U.V.data.a W - U.V.data.p W < U.V.data.a b - U.V.data.p b
    rw [Variation.source_defect_sdim, Variation.source_defect_sdim] at hl
    omega
  exact fun T ht => hU.2 T (excessive_of_numerical ht)

variable (V) {x : B.X}

/-- On a dense open set finitely many local Hodge representations
suffice. Above each weak optimum one of them removes exactly the
restricted monodromy orbit dimension and has constant periods on
the optimum. This uses no additional fixed Hodge structures. -/
theorem finite_exact_tests (hn : NeatLevel (V.V.monodromyGroup x)) :
    ∃ (F : Finset M) (O : Set B.X), IsOpen O ∧ O.Nonempty ∧
      (∀ R ∈ F, V.V.LocalHodgeRepresentation R.V) ∧
      ∀ W ∈ optima (weakDefect (B := B) V.V) (inside (univ : Set B.X)), ((W : Set B.X) ∩ O).Nonempty →
        ∃ R ∈ F, R.V.data.p W = 0 ∧ sdim W = sdim b - R.V.data.p b ∧
          (∀ T, W < T → 0 < R.V.data.p T) ∧
          ∀ T, W ≤ T → V.V.data.a T = R.V.data.a T + V.V.restrictedMonodromyRank W := by
  classical
  obtain ⟨F, O, ho, he, hF, ht⟩ := ranked_stratum (B := B) V.V hn
  obtain ⟨C, hC, hp, ha⟩ := V.exists_stationary_rank (B := B) x
  refine ⟨F.image (fun U => C.plus U), O, ho, he, ?_, ?_⟩
  · intro R hR
    obtain ⟨U, hu, rfl⟩ := Finset.mem_image.mp hR
    exact representation_pair hC (hF U hu)
  intro W hw hw'
  obtain ⟨U, hu, hp', hm, hd, hh⟩ := ht W hw hw'
  refine ⟨C.plus U, Finset.mem_image_of_mem _ hu, ?_⟩
  rw [ShortPower.period_fixed_plus U C hp]
  exact ⟨hp', hd, hh, fun _ h => stationary_interval V C U hC (hF U hu) x hp ha W hp' hm h⟩

/-- Each maximal source drop meeting the open set is itself a maximal
numerically atypical member with period zero for a represented system. -/
theorem maximal_zero_tests (hn : NeatLevel (V.V.monodromyGroup x)) :
    ∃ (F : Finset M) (O : Set B.X), IsOpen O ∧ O.Nonempty ∧
      (∀ R ∈ F, V.V.LocalHodgeRepresentation R.V) ∧
      ∀ W ∈ maximalMembers (excessive V.V b), ((W : Set B.X) ∩ O).Nonempty →
        ∃ R ∈ F, W ∈ R.V.expectedZeroMaxima (B := B) := by
  obtain ⟨F, O, ho, he, hF, ht⟩ := finite_exact_tests V hn
  refine ⟨F, O, ho, he, hF, fun W hw hw' => ?_⟩
  have hweak := source_optima_subset_weak (B := B) V.V _ (optimal_of_excessive hw)
  obtain ⟨R, hR, hp, hd, _, ha⟩ := ht W hweak hw'
  exact ⟨R, hR, maximal_of_increments hw hp hd fun T hT => by rw [ha T hT, ha W le_rfl]; omega⟩

end HorizontalDimension

namespace Variation

private theorem excessive_of_representation {U : Variation B.M s} {V : Variation B.M r}
    (h : V.LocalHodgeRepresentation U) {W : Subvariety B.X}
    (hw : W ∈ excessive U b) : W ∈ excessive V b := by
  have ha := h.increment B.smooth (le_whole W)
  have hh := hw.2
  refine ⟨le_whole W, ?_⟩
  simp only [source_defect_sdim] at hh ⊢
  omega

variable (V : Variation B.M r) {x : B.X}

/-- Away from a proper closed subset, every strict source drop
is covered by an expected period-zero numerical maximum for one
of finitely many local Hodge representations. The converse holds
on the entire base. -/
theorem source_open_eq_period_zero (hn : NeatLevel (V.monodromyGroup x)) :
    ∃ (F : Finset M) (O : Set B.X), IsOpen O ∧ O.Nonempty ∧
      (∀ R ∈ F, V.LocalHodgeRepresentation R.V) ∧
      ∀ t ∈ O, t ∈ ZilberPink.locus (excessive V b) ↔
        ∃ R ∈ F, t ∈ ZilberPink.locus (R.V.expectedZeroMaxima (B := B)) := by
  let U : M := ⟨_, V.endomorphisms, rfl⟩
  obtain ⟨F, O, ho, he, hF, ht⟩ := HorizontalDimension.maximal_zero_tests (B := B) U hn.endomorphisms
  have hs : excessive U.V b = excessive V b := by
    change excessive V.endomorphisms b = excessive V b
    unfold excessive
    rw [V.endomorphisms_defect]
  rw [hs] at ht
  have hR (R) (h : R ∈ F) := V.representation_endomorphisms.trans (hF R h)
  refine ⟨F, O, ho, he, hR, fun t ht' => ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨Z, hz, htz⟩ := mem_iUnion₂.mp h
    have hi := sdim_strictMono B.smooth.1
    obtain ⟨W, hw, hzw⟩ := exists_maximal_above sdim (excessive V b) (sdim b)
      (fun _ h => hi.monotone h.1) (fun _ _ _ _ h => hi h) hz
    obtain ⟨R, hr, hw'⟩ := ht W hw ⟨t, hzw htz, ht'⟩
    exact ⟨R, hr, mem_iUnion₂.mpr ⟨W, hw', hzw htz⟩⟩
  rintro ⟨R, hr, hh⟩
  obtain ⟨W, hw, hwt⟩ := mem_iUnion₂.mp hh
  exact mem_iUnion₂.mpr ⟨W, excessive_of_representation (hR R hr) (excessive_of_numerical hw.1.1), hwt⟩

open private OrbitLoss.atypical_families from ZilberPink.Isolation.Projections in
/-- On one common nonempty Zariski open, the full atypical locus
equals the union of finitely many auxiliary period-zero loci.
All tests are on the original base. -/
theorem atypical_open_eq_period_zero {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup x ≤ Γ) (hl : V.DomainLevel B.smooth x Γ)
    (hn : NeatLevel (V.monodromyGroup x)) (hp : IsProperMap (V.hodgePeriodMap hg B.smooth)) :
    ∃ (F : Finset M) (O : Set B.X), IsOpen O ∧ O.Nonempty ∧
      (∀ R ∈ F, V.LocalHodgeRepresentation R.V) ∧
      ∀ t ∈ O, t ∈ ZilberPink.locus (BKU.atypical V hg) ↔
        ∃ R ∈ F, t ∈ ZilberPink.locus (R.V.expectedZeroMaxima (B := B)) := by
  obtain ⟨F, O, ho, he, hF, ht⟩ := V.source_open_eq_period_zero (B := B) hn
  obtain ⟨P, hP, hne, hb⟩ := V.exists_open_fiber_bound B.smooth
  let D := V.chosenPeriodMap hg ⁻¹' V.hodgeSingular hg
  have hD := V.domainGeometry B.smooth hg hl
  have heq : BKU.atypical V hg = V.data.atypical (inside D) :=
    OrbitLoss.atypical_families hg hl hp
  refine ⟨F, O ∩ P ∩ Dᶜ, (ho.inter hP).inter hD.2.1.isOpen_compl,
    nonempty_preirreducible_inter (ho.inter hP) hD.2.1.isOpen_compl
      (nonempty_preirreducible_inter ho hP he hne) (nonempty_compl.mpr hD.2.2), hF, ?_⟩
  rintro t ⟨⟨hto, htp⟩, htd⟩
  rw [heq, ←ht t hto]
  constructor
  · intro h
    obtain ⟨W, hw, hwt⟩ := mem_iUnion₂.mp h
    rcases hw with hw | hw
    · exact mem_iUnion₂.mpr ⟨W, excessive_of_numerical hw, hwt⟩
    exact (htd (hw.2 hwt)).elim
  intro h
  obtain ⟨W, hw, hwt⟩ := mem_iUnion₂.mp h
  have hd : V.data.δ W < V.data.δ b := by
    have hi := hb W ⟨t, hwt, htp⟩
    have hh := hw.2
    simp only [source_defect_sdim] at hh
    unfold Data.δ
    omega
  obtain ⟨Z, hz, hzt⟩ := mem_iUnion₂.mp (V.subset_numerical_of_period_drop B.smooth hd hwt)
  exact mem_iUnion₂.mpr ⟨Z, .inl hz, hzt⟩

/-- The tests for non-density can be taken on the same base. If
special subvarieties of the original system descend to the algebraic
numbers, the same holds for each test. -/
theorem atypical_nondense_iff_period_zero {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup x ≤ Γ) (hl : V.DomainLevel B.smooth x Γ)
    (hn : NeatLevel (V.monodromyGroup x)) (hp : IsProperMap (V.hodgePeriodMap hg B.smooth)) :
    ∃ F : Finset M, (∀ R ∈ F, V.LocalHodgeRepresentation R.V) ∧
      (V.ArithmeticSpecials (B := B) → ∀ R ∈ F, R.V.ArithmeticSpecials (B := B)) ∧
      (¬ Dense (ZilberPink.locus (BKU.atypical V hg)) ↔
        ∀ R ∈ F, ¬ Dense (ZilberPink.locus (R.V.expectedZeroMaxima (B := B)))) := by
  obtain ⟨F, O, ho, he, hF, ht⟩ := V.atypical_open_eq_period_zero (B := B) hg hl hn hp
  refine ⟨F, hF, fun h R hR => h.representation (hF R hR), ?_⟩
  let Q := fun R : M => ZilberPink.locus (R.V.expectedZeroMaxima (B := B))
  constructor
  · intro h R hr hd
    apply h
    exact Dense.mono (fun t ht' => (ht t ht'.1).mpr ⟨R, hr, ht'.2⟩)
      ((ho.dense he).inter_of_isOpen_left hd ho)
  intro h hd
  have hall : Dense (⋃ R : ↥F, Q R.val) := by
    apply Dense.mono _ ((ho.dense he).inter_of_isOpen_left hd ho)
    rintro t ⟨hto, ht'⟩
    obtain ⟨R, hR, htR⟩ := (ht t hto).mp ht'
    exact mem_iUnion.mpr ⟨⟨R, hR⟩, htR⟩
  obtain ⟨R, hr⟩ := HorizontalDimension.dense_select (B := B) hall
  exact h R.val R.property hr

/-- Under descent it suffices to test the algebraic points on the
specified maximal members. This gives no orbit-size or height estimate. -/
theorem atypical_nondense_iff_algebraic_period_zero {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup x ≤ Γ) (hl : V.DomainLevel B.smooth x Γ)
    (hn : NeatLevel (V.monodromyGroup x)) (hp : IsProperMap (V.hodgePeriodMap hg B.smooth))
    (hb : B.M.StableOverAlgebraics) (ha : V.ArithmeticSpecials (B := B)) :
    ∃ F : Finset M, (∀ R ∈ F, V.LocalHodgeRepresentation R.V) ∧
      (¬ Dense (ZilberPink.locus (BKU.atypical V hg)) ↔
        ∀ R ∈ F, ¬ Dense {t ∈ ZilberPink.locus (R.V.expectedZeroMaxima (B := B)) | B.M.AlgebraicPoint t}) := by
  obtain ⟨F, hF, hs, ht⟩ := V.atypical_nondense_iff_period_zero (B := B) hg hl hn hp
  refine ⟨F, hF, ht.trans ⟨fun h R hr hd => h R hr (Dense.mono (fun _ ht => ht.1) hd), ?_⟩⟩
  intro h R hr hd
  apply h R hr
  let Q := ZilberPink.locus (R.V.expectedZeroMaxima (B := B))
  have hi : Q ⊆ closure {t ∈ Q | B.M.AlgebraicPoint t} := by
    refine iUnion₂_subset fun W hw => ?_
    have he := hb.closure_algebraicPoints (hs ha R hr W hw.1.1.1)
    rw [←he]
    exact closure_mono fun t ht => ⟨mem_iUnion₂.mpr ⟨W, hw, ht.1⟩, ht.2⟩
  exact fun t => closure_minimal hi isClosed_closure (hd t)

end Variation
end
end ZilberPink.Coordinates

/-! ## Period-zero tests inside singular inputs -/

namespace ZilberPink.Coordinates

open Set RankSections
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) {x : B.X} {Y : Subvariety B.X}

/-- Images in the original base. Only the system on the smooth piece
is used to compute the numerical maxima. -/
def SmoothPiece.periodZeroImages (P : SmoothPiece B Y) (F : Finset (WeightedVariation P.B.M 0)) : Set B.X :=
  ⋃ R ∈ F, P.val '' ZilberPink.locus (R.V.expectedZeroMaxima (B := P.B))

/-- On any smooth piece of the input there are finitely many tests.
Their images lie in the locus of strict source drops. They cover the strict drop
locus away from a proper closed subset of the input. -/
theorem Variation.period_zero_on_piece (hn : NeatLevel (V.monodromyGroup x)) (P : SmoothPiece B Y) :
    ∃ (F : Finset (WeightedVariation P.B.M 0)) (D : Set B.X),
      (∀ R ∈ F, (V.pullback P.regular).LocalHodgeRepresentation R.V) ∧
      IsClosed D ∧ D ⊂ (Y : Set B.X) ∧ P.periodZeroImages F ⊆ ZilberPink.locus (excessive V Y) ∧
      ZilberPink.locus (excessive V Y) ⊆ P.periodZeroImages F ∪ D := by
  let U := V.pullback P.regular
  obtain ⟨F, O, ho, he, hF, h⟩ := U.source_open_eq_period_zero (B := P.B)
    (hn.pullback P.regular (Classical.arbitrary P.B.X))
  obtain ⟨H, hH, hO⟩ := P.embedding.isInducing.isOpen_iff.mp ho
  let D := (Y : Set B.X) ∩ (P.U ∩ H)ᶜ
  have hd : D ⊂ (Y : Set B.X) := by
    obtain ⟨t, ht⟩ := he
    have hh := P.range_val.le (mem_range_self t)
    exact lt_of_le_of_ne inter_subset_left fun e => (e.ge hh.2).2 ⟨hh.1, hO.ge ht⟩
  have test (W : Subvariety P.B.X) : W ∈ excessive U (whole P.B.X) ↔
      P.regular.imageClosure W ∈ excessive V Y := by
    have hu : Monotone P.regular.imageClosure := fun _ _ h => closure_mono (image_mono h)
    have hw := (hu (le_whole W)).trans_eq P.image_of_whole
    unfold excessive U
    simp only [mem_setOf_eq, P.defect_on_piece, P.image_of_whole, hw, le_whole, true_and]
  refine ⟨F, D, hF, Y.isClosed.inter (P.isOpen.inter hH).isClosed_compl, hd, ?_, ?_⟩
  · refine iUnion₂_subset fun R hR => ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨W, hW, hwt⟩ := mem_iUnion₂.mp ht
    have hw := Variation.excessive_of_representation (hF R hR) (excessive_of_numerical hW.1.1)
    exact mem_iUnion₂.mpr ⟨_, (test W).mp hw, subset_closure (mem_image_of_mem _ hwt)⟩
  refine iUnion₂_subset fun Z hZ t ht => ?_
  by_cases hh : t ∈ P.U ∩ H
  · obtain ⟨s, rfl⟩ := P.range_val.ge ⟨hh.1, hZ.1 ht⟩
    obtain ⟨W, hw, hs⟩ := OrbitLoss.lift_on_piece P hZ.1 ht
    obtain ⟨R, hr, ht'⟩ := (h s (hO.le hh.2)).mp (mem_iUnion₂.mpr ⟨W, (test W).mpr (hw.symm ▸ hZ), hs⟩)
    exact .inl (mem_iUnion₂.mpr ⟨R, hr, mem_image_of_mem _ ht'⟩)
  exact .inr ⟨hZ.1 ht, hh⟩

/-- The list for each input can be fixed before selecting a subset
of the base on which to test density. -/
private theorem piece_tests (hn : NeatLevel (V.monodromyGroup x))
    (P : ∀ Y : Subvariety B.X, SmoothPiece B Y) :
    ∃ F : ∀ Y, Finset (WeightedVariation (P Y).B.M 0),
      (∀ Y R, R ∈ F Y → (V.pullback (P Y).regular).LocalHodgeRepresentation R.V) ∧
      ∀ (Y : Subvariety B.X) (S : Set B.X),
        (¬ (Y : Set B.X) ⊆ closure ((P Y).periodZeroImages (F Y) ∩ S)) ↔
        ∃ D : Set B.X, IsClosed D ∧ D ⊂ (Y : Set B.X) ∧
          ∀ W ≤ Y, V.data.e W < V.data.e Y → (W : Set B.X) ∩ S ⊆ D := by
  choose F D hF hd hl hi hc using fun Y => V.period_zero_on_piece hn (P Y)
  refine ⟨F, hF, fun Y S => ⟨?_, ?_⟩⟩
  · intro h
    let A := closure ((P Y).periodZeroImages (F Y) ∩ S)
    have ha : IsClosed A := isClosed_closure
    have hm : ¬ (Y : Set B.X) ⊆ A ∪ D Y := fun hh =>
      (isPreirreducible_iff_isClosed_union_isClosed.mp Y.isIrreducible.2 _ _ ha (hd Y) hh).elim h (hl Y).not_ge
    refine ⟨(Y : Set B.X) ∩ (A ∪ D Y), Y.isClosed.inter (ha.union (hd Y)),
      lt_of_le_of_ne inter_subset_left (fun e => hm (e.ge.trans inter_subset_right)), ?_⟩
    rintro W hw ht t ⟨hwt, hst⟩
    refine ⟨hw hwt, ?_⟩
    rcases hc Y (mem_iUnion₂.mpr ⟨W, ⟨hw, ht⟩, hwt⟩) with hh|hh
    · exact .inl (subset_closure ⟨hh, hst⟩)
    exact .inr hh
  rintro ⟨T, hT, ht, h⟩ hh
  apply ht.not_ge
  refine hh.trans (closure_minimal ?_ hT)
  rintro t ⟨hy, hs⟩
  obtain ⟨W, hw, hwt⟩ := mem_iUnion₂.mp (hi Y hy)
  exact h W hw.1 hw.2 ⟨hwt, hs⟩

/-- For a fixed variation, finiteness of source optima in *every*
closed input is equivalent to non-density of finitely many
period-zero tests per irreducible input. With arithmetic special
subvarieties it suffices to take algebraic inputs and algebraic
points of the images. The pieces need not descend. -/
theorem Variation.finiteOptima_iff_period_zero (hn : NeatLevel (V.monodromyGroup x))
    (P : ∀ Y : Subvariety B.X, SmoothPiece B Y) :
    ∃ F : ∀ Y, Finset (WeightedVariation (P Y).B.M 0),
      (∀ Y R, R ∈ F Y → (V.pullback (P Y).regular).LocalHodgeRepresentation R.V) ∧
      (V.FiniteOptima ↔ ∀ Y : Subvariety B.X, ¬ (Y : Set B.X) ⊆ closure ((P Y).periodZeroImages (F Y))) ∧
      (B.M.StableOverAlgebraics → V.ArithmeticSpecials (B := B) →
        (V.FiniteOptima ↔ ∀ Y : Subvariety B.X, Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) →
          ¬ (Y : Set B.X) ⊆ closure {t ∈ (P Y).periodZeroImages (F Y) | B.M.AlgebraicPoint t})) := by
  obtain ⟨F, hF, h⟩ := piece_tests V hn P
  have test (Y : Subvariety B.X) :
      (¬ (Y : Set B.X) ⊆ closure ((P Y).periodZeroImages (F Y))) ↔ V.BoundsDrops Y := by
    simpa only [inter_univ, Variation.BoundsDrops] using h Y univ
  letI := B.M.noetherian
  have iff_all := nonDenseDrops_iff_finite_optima V.data.e B.smooth.1
  have needed (hv : V.FiniteOptima) (Y : Subvariety B.X) :=
    (test Y).mpr (iff_all.mpr hv Y)
  refine ⟨F, hF, ⟨needed, fun ht => iff_all.mp (fun Y => (test Y).mp (ht Y))⟩, ?_⟩
  refine fun hb ha => ⟨fun hv Y _ hy => needed hv Y (hy.trans (closure_mono fun _ ht => ht.1)), ?_⟩
  intro ht
  apply (ha.finiteOptima_iff_arithmetic_drops hb).mpr
  intro Y hy
  obtain ⟨D, hD, hd, hW⟩ := (h Y {t | B.M.AlgebraicPoint t}).mp (ht Y hy)
  refine ⟨D, hD, hd, fun W hw hA he => ?_⟩
  rw [←hb.closure_algebraicPoints hA]
  exact closure_minimal (hW W hw he) hD

end
end ZilberPink.Coordinates

/-! ## Recovering the statement with the singular-image clause -/

namespace ZilberPink.Coordinates

open Set WeightedVariation
open private OrbitLoss.atypical_families from ZilberPink.Isolation.Projections
noncomputable section

/-- On a fixed base the two optimality problems are the whole base
and the closed preimage of the singular locus of the period image. -/
theorem Variation.FiniteOptima.maximal_atypical {B : ModelObj} {r : ℕ} {V : Variation B.M r}
    (h : V.FiniteOptima) {x : B.X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup x ≤ Γ) (hl : V.DomainLevel B.smooth x Γ)
    (hp : IsProperMap (V.hodgePeriodMap hg B.smooth)) :
    (maximalMembers (BKU.atypical V hg)).Finite := by
  rw [OrbitLoss.atypical_families hg hl hp]
  have hs : inside (univ : Set B.X) = univ := eq_univ_of_forall fun _ => subset_univ _
  have hf := h univ isClosed_univ
  rw [hs] at hf
  exact (Data.finite_maxima (V.data_bounds B.smooth) _ hf (h _ (V.domainGeometry B.smooth hg hl).2.1)).2

/-- The universal non-density test includes only systems of weight
zero. The conclusion concerns the full conjecture at proper levels.
The non-density assertion remains an unproved hypothesis. -/
theorem BKU.conjecture_iff_expected_zero :
    BKU.Conjecture ↔ ∀ (B : ModelObj) (U : WeightedVariation B.M 0),
      ¬ Dense (ZilberPink.locus (U.V.expectedZeroMaxima (B := B))) := by
  constructor
  · intro h B U hd
    have ha := BKU.conjecture_iff_analytic.mp h
    have hz := zilberPink_iff_moving_generic_bound.mpr (analyticZilberPink_iff_moving.mp ha)
    apply zilberPink_iff_numerical_nondensity.mp hz B U.r U.V
    refine (hd.mono ?_).closure_eq
    exact iUnion₂_subset fun W hw => subset_iUnion₂_of_subset W hw.1.1 Subset.rfl
  intro h B r D z Γ hg hi hf hn hp
  have hl := D.atlas.arithmeticLevel_of_connected B.smooth z hi hf
  apply Variation.FiniteOptima.maximal_atypical (B := B) _ hg hl.domain hp
  let P := AnchorSpread.piece B
  obtain ⟨F, _, ht, _⟩ := D.atlas.finiteOptima_iff_period_zero (B := B) (hn.mono hg) P
  refine ht.mpr fun Y hy => ?_
  let Q := fun R : ↥(F Y) => ZilberPink.locus (R.val.V.expectedZeroMaxima (B := (P Y).B))
  have hm : (P Y).periodZeroImages (F Y) ⊆ (P Y).val '' (⋃ R, Q R) := by
    refine iUnion₂_subset fun R hR => image_mono ?_
    exact subset_iUnion Q ⟨R, hR⟩
  have hd : Dense (⋃ R, Q R) := by
    intro t
    rw [(P Y).embedding.closure_eq_preimage_closure_image]
    exact closure_mono hm (hy ((P Y).range_val.le (mem_range_self t)).2)
  obtain ⟨R, hR⟩ := HorizontalDimension.dense_select (B := (P Y).B) hd
  exact h (P Y).B R.val hR

end
end ZilberPink.Coordinates
