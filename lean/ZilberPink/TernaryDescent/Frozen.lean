import ZilberPink.BKUFrozenRank
import ZilberPink.TernaryDescent.Fields
import ZilberPink.Correspondences.Curves

/-!
# Orbit loss after freezing a fiber on a curve

Assume monodromy accounts for the full generic orbit dimension.
A new loss of at least two in a frozen pair must come from a point
special on the square or a correspondence of loss at least two.
One-sided fibers are excluded by comparing the two frozen ranks.
-/

namespace ZilberPink.Coordinates
open Set
noncomputable section
variable {A B : ModelObj}

private theorem axis_or_whole (hd : sdim (whole A.X) = 1)
    {f : B.X → A.X} (hf : B.M.RegularInCharts A.M f) (Z : Subvariety B.X)
    {o : B.X} (ho : o ∈ (Z : Set B.X)) :
    hf.imageClosure Z = whole A.X ∨ ∀ z ∈ (Z : Set B.X), f z = f o := by
  letI := A.M.t1
  by_cases h : hf.imageClosure Z = whole A.X
  · exact .inl h
  obtain ⟨x, hx⟩ := eq_point_of_lt_curve A.smooth.1 hd.le h
  have he (z : B.X) (hz : z ∈ (Z : Set B.X)) : f z = x := by
    have hm : f z ∈ (hf.imageClosure Z : Set A.X) := subset_closure (mem_image_of_mem _ hz)
    rwa [hx] at hm
  exact .inr fun z hz => (he z hz).trans (he o ho).symm

/-- A divisor through a point missing some of each coordinate
fiber must dominate both curves. -/
private theorem point_or_both (ha : sdim (whole A.X) = 1) (hb : sdim (whole B.X) = 1)
    (Z : Subvariety (A.product B).X) (x : A.X) (y : B.X) (h : ⟨x, y⟩ ∈ (Z : Set (A.product B).X))
    (hl : ∃ t : B.X, ⟨x, t⟩ ∉ (Z : Set (A.product B).X))
    (hr : ∃ t : A.X, ⟨t, y⟩ ∉ (Z : Set (A.product B).X)) :
    Z = point (X := (A.product B).X) ⟨x, y⟩ ∨
      (A.M.regular_fst B.M).imageClosure Z = whole A.X ∧
      (A.M.regular_snd B.M).imageClosure Z = whole B.X := by
  rcases axis_or_whole (B := A.product B) ha (A.M.regular_fst B.M) Z h with h₁ | h₁ <;>
    rcases axis_or_whole (B := A.product B) hb (A.M.regular_snd B.M) Z h with h₂ | h₂
  · exact .inr ⟨h₁, h₂⟩
  · obtain ⟨t, ht⟩ := hr
    let k := A.M.regular_id.segreMk (A.M.regular_const B.M y)
    have he : ((A.M.regular_fst B.M).imageClosure Z : Set A.X) ⊆
        {u | ⟨u, y⟩ ∈ (Z : Set (A.product B).X)} := by
      refine closure_minimal ?_ (Z.isClosed.preimage k.continuous)
      rintro _ ⟨z, hz, rfl⟩
      have hm : z.snd = y := h₂ z hz
      exact hm ▸ hz
    exact (ht (he (h₁.ge (mem_univ t)))).elim
  · obtain ⟨t, ht⟩ := hl
    let k := (B.M.regular_const A.M x).segreMk B.M.regular_id
    have he : ((A.M.regular_snd B.M).imageClosure Z : Set B.X) ⊆
        {u | ⟨x, u⟩ ∈ (Z : Set (A.product B).X)} := by
      refine closure_minimal ?_ (Z.isClosed.preimage k.continuous)
      rintro _ ⟨z, hz, rfl⟩
      have hm : z.fst = x := h₁ z hz
      exact hm ▸ hz
    exact (ht (he (h₂.ge (mem_univ t)))).elim
  · exact .inl (le_antisymm (fun z hz => ProjectiveModel.Product.ext (h₁ z hz) (h₂ z hz))
      (singleton_subset_iff.mpr h))

namespace Variation
variable {r : ℕ} (V : Variation A.M r)
local notation "W" => V.productSum V rfl
local notation "Sq" => ModelObj.X (A.product A)

/-- New exceptional points depend on the frozen point, but the
correspondences in this alternative do not. -/
theorem frozen_loss_alternative (ha : sdim (whole A.X) = 1) (hm : V.OrbitFromMonodromy)
    {x u : A.X} (hx : (V.frozenPair u).highOrbitLoss (B := A) x) (hn : ¬ V.highOrbitLoss (B := A) x) :
    point (X := Sq) ⟨x, u⟩ ∈ (W).data.special ∨
      ∃ Z : Subvariety Sq, (A.M.regular_fst A.M).imageClosure Z = whole A.X ∧
        (A.M.regular_snd A.M).imageClosure Z = whole A.X ∧
        (W).data.a Z + 2 ≤ (W).data.a (whole Sq) ∧ ⟨x, u⟩ ∈ (Z : Set Sq) := by
  letI := (A.M.segre A.M).t1
  let o : Sq := ⟨x, u⟩
  obtain ⟨Z, hZ, hle, he⟩ := (W).exists_special_above (A.product A).smooth.1 (point o)
  have ho := hle (mem_singleton o)
  have hr : (W).data.a Z = (V.frozenPair u).pointOrbitRank x := by
    rw [←(W).domain_eq_smooth (A.product A).smooth hle he.symm, domain_point]
    rfl
  rw [highOrbitLoss, domain_point] at hx hn
  obtain ⟨t, _, ht⟩ := ((V.frozenPair u).domain_isGreatest (whole A.X)).1
  have hv : (W).pointOrbitRank (⟨t, u⟩ : Sq) = (V.frozenPair u).data.a (whole A.X) := ht
  have hw : (W).data.a Z + 2 ≤ (W).data.a (whole Sq) :=
    (hr.symm ▸ hx).trans (hv.symm.le.trans (((W).domain_isGreatest _).2 ⟨_, mem_univ _, rfl⟩))
  have hh : ⟨t, u⟩ ∉ (Z : Set (A.M.Product A.M)) := by
    intro h
    have hk : (W).pointOrbitRank (⟨t, u⟩ : Sq) ≤ (W).data.a Z := ((W).domain_isGreatest Z).2 ⟨_, h, rfl⟩
    rw [hv, hr] at hk
    omega
  obtain ⟨v, _, hv⟩ := ((V.frozenPair x).domain_isGreatest (whole A.X)).1
  have hi : ⟨x, v⟩ ∉ (Z : Set (A.M.Product A.M)) := by
    intro h
    have hk := ((W).domain_isGreatest Z).2 ⟨_, h, rfl⟩
    change (V.frozenPair v).pointOrbitRank x ≤ _ at hk
    rw [V.frozenPair_rank_swap, hv, hr] at hk
    have h₁ (y : A.X) : (V.frozenPair y).data.a (whole A.X) = V.pointOrbitRank y + V.data.a (whole A.X) :=
      V.frozen_sum_rank (A := A) (B := A) V rfl hm y
    rw [h₁] at hk hx
    have hu := (V.domain_isGreatest (whole A.X)).2 ⟨u, mem_univ _, rfl⟩
    omega
  rcases point_or_both ha ha Z x u ho ⟨v, hi⟩ ⟨t, hh⟩ with h | ⟨h₁, h₂⟩
  · exact .inl (h ▸ hZ)
  exact .inr ⟨Z, h₁, h₂, hw, ho⟩

end Variation
end
end ZilberPink.Coordinates

/-!
## Points detected on the external square of a variation on a curve

One set contains all points of orbit loss at least two on the curve
and both coordinates of each special singleton on the square.
The set may always be taken countable. Under field-of-definition
hypotheses it may be taken to be the points algebraic over one field.
-/

namespace ZilberPink.Coordinates.Variation
open Set
open ModelObj.CountableConjugates (image_parameters)
noncomputable section

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r)

def SquareSites (S : Set A.X) : Prop :=
  (∀ x, V.highOrbitLoss (B := A) x → x ∈ S) ∧
  ∀ x y, ZilberPink.point (X := (A.product A).X) ⟨x, y⟩ ∈ (V.productSum V rfl).data.special →
    x ∈ S ∧ y ∈ S

namespace SquareSites

private theorem special_of_loss (hd : sdim (whole A.X) ≤ 1)
    {x : A.X} (hx : V.highOrbitLoss (B := A) x) : ZilberPink.point x ∈ V.data.special := by
  intro Y hY he
  have hwhole : Y = whole A.X := by
    by_contra hn
    have h₁ := sdim_strictMono A.smooth.1 hY
    have h₂ := sdim_strictMono A.smooth.1 (lt_of_le_of_ne (le_whole Y) hn)
    rw [A.point_dim] at h₁
    omega
  subst Y
  have h := V.domain_eq_smooth A.smooth (le_whole (ZilberPink.point x)) he.symm
  unfold highOrbitLoss at hx
  omega

private theorem countable_points :
    {x : A.X | ZilberPink.point x ∈ V.data.special}.Countable := by
  have hi : Function.Injective (ZilberPink.point : A.X → Subvariety A.X) :=
    fun _ _ h => singleton_injective (congrArg (fun T : Subvariety A.X => (T : Set A.X)) h)
  exact (V.countable_special_smooth A.smooth (V.closedTransported A.smooth)).preimage hi

theorem exists_countable (hd : sdim (whole A.X) ≤ 1) :
    ∃ S : Set A.X, S.Countable ∧ V.SquareSites (A := A) S := by
  let B := A.product A
  let W := V.productSum V rfl
  let S := {x : A.X | ZilberPink.point x ∈ V.data.special}
  let T := {z : B.X | ZilberPink.point z ∈ W.data.special}
  let p : B.X → A.X := ProjectiveModel.Product.fst
  let q : B.X → A.X := ProjectiveModel.Product.snd
  have ht := countable_points (A := B) W
  refine ⟨S ∪ (p '' T ∪ q '' T), (countable_points V).union ((ht.image p).union (ht.image q)),
    fun _ hx => Or.inl (special_of_loss V hd hx), fun x y h => ?_⟩
  exact ⟨Or.inr (Or.inl ⟨⟨x, y⟩, h, rfl⟩), Or.inr (Or.inr ⟨⟨x, y⟩, h, rfl⟩)⟩

theorem arithmetic (hd : sdim (whole A.X) ≤ 1) (ha : A.M.StableOverAlgebraics)
    (hV : V.ArithmeticSpecials (B := A)) (hW : (V.productSum V rfl).ArithmeticSpecials (B := A.product A)) :
    V.SquareSites (A := A) {x | A.M.AlgebraicPoint x} := by
  refine ⟨fun x hx => (ha.singleton_iff_algebraicPoint x).mp (hV _ (special_of_loss V hd hx)), ?_⟩
  intro x y h
  have hb := A.M.stableOverAlgebraics_segre A.M ha ha
  letI := (A.M.segre A.M).t1
  let z : A.M.Product A.M := ⟨x, y⟩
  have hz := (hb.singleton_iff_algebraicPoint z).mp (hW _ h)
  have he (σ : ArithmeticAut) : ha.act σ x = x ∧ ha.act σ y = y := by
    have hr := hb.act_of_algebraicPoint σ hz
    rw [A.M.act_segre A.M ha ha] at hr
    exact ⟨congrArg ProjectiveModel.Product.fst hr, congrArg ProjectiveModel.Product.snd hr⟩
  have hp (u) (hu : ∀ σ, ha.act σ u = u) : A.M.AlgebraicPoint u := by
    apply (ha.singleton_iff_algebraicPoint u).mp
    apply (ha.definedOverAlgebraics_iff_invariant isClosed_singleton).mpr
    intro σ
    rw [image_singleton, hu σ]
  exact ⟨hp x (fun σ => (he σ).1), hp y (fun σ => (he σ).2)⟩

private theorem image_points {B : ModelObj} {f : B.X → A.X} (hf : B.M.RegularInCharts A.M f) :
    ∃ T : Finset ℂ, ∀ S : Finset ℂ, ∀ z, B.CountableConjugates S {z} →
      A.CountableConjugates (S ∪ T) {f z} := by
  obtain ⟨T, hT⟩ := image_parameters hf
  refine ⟨T, fun S z hz => ?_⟩
  have he := hT S (ZilberPink.point z) hz
  have hp : hf.imageClosure (ZilberPink.point z) = ZilberPink.point (f z) := by
    apply le_antisymm
    · exact closure_minimal (image_subset_iff.mpr (singleton_subset_iff.mpr rfl)) isClosed_singleton
    exact singleton_subset_iff.mpr (subset_closure ⟨z, rfl, rfl⟩)
  rw [hp] at he
  exact he

theorem parameters (hd : sdim (whole A.X) ≤ 1) (hV : V.CommonField (A := A))
    (hW : (V.productSum V rfl).CommonField (A := A.product A)) :
    ∃ S : Finset ℂ, ∀ K : IntermediateField ℚ ℂ, (∀ c ∈ S, c ∈ K) →
      V.SquareSites (A := A) {x | ∀ i, IsAlgebraic K (A.M.normalizedCoords x i)} := by
  classical
  obtain ⟨S, hS⟩ := hV
  obtain ⟨T, hT⟩ := hW
  obtain ⟨P, hP⟩ := image_points (A := A) (B := A.product A) (A.M.regular_fst A.M)
  obtain ⟨Q, hQ⟩ := image_points (A := A) (B := A.product A) (A.M.regular_snd A.M)
  refine ⟨S ∪ (T ∪ P) ∪ (T ∪ Q), fun K hK => ⟨?_, ?_⟩⟩
  · intro x hx
    have he : A.CountableConjugates S {x} := hS _ (special_of_loss V hd hx)
    exact he.point K (fun c hc => hK c (by simp [hc]))
  intro x y h
  let z : (A.product A).X := ⟨x, y⟩
  have he : (A.product A).CountableConjugates T {z} := hT _ h
  exact ⟨(hP T z he).point K (fun c hc => hK c (Finset.mem_union_left _ (Finset.mem_union_right S hc))),
    (hQ T z he).point K (fun c hc => hK c (Finset.mem_union_right _ hc))⟩

end SquareSites
end
end ZilberPink.Coordinates.Variation

/-!
## Uniformity in the frozen point

Only high losses new to the frozen pair are counted. Inside the
distinguished set on both coordinates there is no estimate.
-/

namespace ZilberPink.Coordinates.Variation
open Set SpinProduct
noncomputable section
variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} {S : Set A.X}

theorem SquareSites.uniform_frozen (h : V.SquareSites (A := A) S)
    (hd : sdim (whole A.X) = 1) (hm : V.OrbitFromMonodromy) :
    ∃ N : ℕ, ∀ u : A.X,
      let T := {x | (V.frozenPair u).highOrbitLoss (B := A) x ∧
        ¬ V.highOrbitLoss (B := A) x ∧ (x ∉ S ∨ u ∉ S)}
      T.Finite ∧ T.ncard ≤ N := by
  let C := V.coupledCurves (A := A) (B := A) V rfl
  have hc : C.Finite := V.coupledCurves_finite V rfl hd hd
  have hp (Y : Subvariety (A.product A).X) (hY : Y ∈ C) : Y ≠ whole _ := by
    intro he
    have hh := hY.2.2
    rw [he] at hh
    exact (not_le_of_gt (lt_add_of_pos_right _ (by norm_num : (0 : ℤ) < 2))) hh
  obtain ⟨N, hN⟩ := ModelObj.correspondence_fibers hd hd hc hp (fun _ hy => hy.2.1)
  refine ⟨N, fun u => ?_⟩
  intro T
  have ht : T ⊆ {x | ∃ Y ∈ C, ProjectiveModel.Product.mk x u ∈ (Y : Set (A.product A).X)} := by
    rintro x ⟨hx, hn, he⟩
    rcases V.frozen_loss_alternative hd hm hx hn with hs | ⟨Y, h₁, h₂, h₃, hY⟩
    · obtain ⟨h₁, h₂⟩ := h.2 x u hs
      exact (he.elim (fun hg => hg h₁) (fun hg => hg h₂)).elim
    exact ⟨Y, ⟨h₁, h₂, h₃⟩, hY⟩
  exact ⟨(hN u).1.subset ht, (ncard_le_ncard ht (hN u).1).trans (hN u).2⟩

variable {z : A.X} (D : V.MonodromySplit A.smooth z)
local notation "U" => D.moving.variation

/-- The set is chosen using the moving variation alone. A fixed
factor can add exceptional points outside it, but only finitely many. -/
theorem MonodromySplit.finite_outside (hd : sdim (whole A.X) = 1)
    (h : (U).SquareSites (A := A) S) :
    {x | V.highOrbitLoss (B := A) x ∧ x ∉ S}.Finite := by
  obtain ⟨N, hN⟩ := h.uniform_frozen hd D.fullLie.orbitFromMonodromy
  obtain ⟨C, _, hC⟩ := D.frozen_increments_on (A := A) Sᶜ
  refine (C.finite_toSet.biUnion (fun u _ => (hN u).1)).subset ?_
  rintro x ⟨hx, hs⟩
  obtain ⟨u, hu, hh⟩ := hC x hs
  refine mem_iUnion₂.mpr ⟨u, hu, ?_, fun he => hs (h.1 x he), Or.inl hs⟩
  have he := hh (ZilberPink.point x) _ rfl (le_whole _)
  unfold highOrbitLoss at hx ⊢
  omega

/-- The field is determined by the moving system. The number of
exceptions can depend on the fixed part. -/
theorem MonodromySplit.finite_transcendental (hd : sdim (whole A.X) = 1)
    (ha : A.M.StableOverAlgebraics) (hu : (U).ArithmeticSpecials (B := A))
    (hs : PairDrop.SquareSpecials (B := A) D.moving.weighted) :
    {x | V.highOrbitLoss (B := A) x ∧ ¬ A.M.AlgebraicPoint x}.Finite :=
  D.finite_outside hd (SquareSites.arithmetic U hd.le ha hu hs)

theorem finite_ternary_transcendental (hd : sdim (whole A.X) = 1)
    (ha : A.M.StableOverAlgebraics) (hV : HasTernaryIdeals (B := A) V) :
    {x | V.highOrbitLoss (B := A) x ∧ ¬ A.M.AlgebraicPoint x}.Finite := by
  obtain ⟨_, E, hE⟩ := hV
  have ht := full_moving hE
  exact E.finite_transcendental hd ha (ht.arithmetic ha)
    ((ht.external ht rfl).arithmetic (A.M.stableOverAlgebraics_segre A.M ha ha))

theorem finiteOptima_iff_arithmeticPoints_of_finite_outside (hd : sdim (whole A.X) = 1)
    (ha : A.M.StableOverAlgebraics)
    (h : {x | V.highOrbitLoss (B := A) x ∧ ¬ A.M.AlgebraicPoint x}.Finite) :
    V.FiniteOptima ↔ V.BoundsArithmeticPoints (whole A.X) := by
  refine ⟨fun ho => (boundsDrops_of_finite (ho _ (whole A.X).isClosed)).arithmeticPoints, ?_⟩
  rintro ⟨C, hC, hn, hl⟩
  apply (V.finiteOptima_iff_loss_two (B := A) hd.le).mpr
  refine (h.union (A.M.finite_proper_curve hd.le hC (subset_univ _) hn)).subset ?_
  intro x hx
  by_cases he : A.M.AlgebraicPoint x
  · refine Or.inr (hl x (mem_univ x) ((ha.singleton_iff_algebraicPoint x).mpr he) ?_)
    rw [source_defect_sdim, hd]
    change V.pointOrbitRank x + 2 ≤ V.data.a (whole A.X) at hx
    omega
  refine Or.inl ⟨?_, he⟩
  rwa [highOrbitLoss, domain_point]

theorem ternary_finiteOptima_iff_arithmeticPoints (hd : sdim (whole A.X) = 1)
    (ha : A.M.StableOverAlgebraics) (hV : HasTernaryIdeals (B := A) V) :
    V.FiniteOptima ↔ V.BoundsArithmeticPoints (whole A.X) :=
  finiteOptima_iff_arithmeticPoints_of_finite_outside hd ha (finite_ternary_transcendental hd ha hV)

end
end ZilberPink.Coordinates.Variation

/-!
## The actual atypical locus on a curve

At a domain level where the period map is proper, the singularity test
adds at most finitely many points to those of orbit loss at least two.
This conclusion does not require arithmetic descent of the period image
or of its singular locus.
-/

namespace ZilberPink.Coordinates.BKU
open Set DomainQuotient
noncomputable section
variable {A : ModelObj} {r : ℕ} (V : Variation A.M r) {z : A.X}
    {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel A.smooth z Γ) (hp : IsProperMap (V.hodgePeriodMap hg A.smooth))
include hl hp

theorem finite_outside_curve_iff (hd : sdim (whole A.X) ≤ 1) (S : Set A.X) :
    {x ∈ ZilberPink.locus (atypical V hg) | x ∉ S}.Finite ↔
      {x | V.highOrbitLoss (B := A) x ∧ x ∉ S}.Finite := by
  rw [atypical_eq V hg A.smooth hl hp, V.atypicalBySheaf_eq, V.atypicalByDimension_eq A.smooth hg hl,
    Variation.chosenCombined, V.chosenImageNumerical_eq]
  constructor
  · intro hf
    refine hf.subset ?_
    rintro x ⟨hx, hs⟩
    rw [Variation.highOrbitLoss, V.domain_point] at hx
    have ht : ZilberPink.point x ∈ V.imageNumerical z :=
      (V.imageNumerical_curve_iff_smooth A.smooth hd z).mpr ⟨x, rfl, hx⟩
    exact ⟨mem_iUnion₂.mpr ⟨ZilberPink.point x, Or.inl ht, rfl⟩, hs⟩
  intro hf
  have h := V.domainGeometry A.smooth hg hl
  have he := A.M.finite_proper_curve hd h.2.1 (subset_univ _) (fun he => h.2.2 (univ_subset_iff.mp he))
  refine (hf.union he).subset ?_
  rintro x ⟨hx, hs⟩
  obtain ⟨Y, hn | ⟨_, ht⟩, hy⟩ := mem_iUnion₂.mp hx
  · obtain ⟨y, he, hr⟩ := (V.imageNumerical_curve_iff_smooth A.smooth hd z).mp hn
    rw [he] at hy
    have hxy := mem_singleton_iff.mp hy
    left
    refine ⟨?_, hs⟩
    rwa [Variation.highOrbitLoss, V.domain_point, hxy]
  exact Or.inr (image_subset_iff.mp ht hy)

/-- This counts actual points of the union, including those selected
only by the singularity of the whole period image. The finite set
can depend on the fixed part and the chosen level. -/
theorem finite_ternary_transcendental (hd : sdim (whole A.X) = 1)
    (ha : A.M.StableOverAlgebraics) (hV : SpinProduct.HasTernaryIdeals (B := A) V) :
    {x ∈ ZilberPink.locus (atypical V hg) | ¬ A.M.AlgebraicPoint x}.Finite :=
  (finite_outside_curve_iff V hg hl hp hd.le {x | A.M.AlgebraicPoint x}).mpr
    (Variation.finite_ternary_transcendental hd ha hV)

end
end ZilberPink.Coordinates.BKU
