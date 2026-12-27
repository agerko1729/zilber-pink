import ZilberPink.MovingPeriods.Horizontal
import ZilberPink.MovingPeriods.Correspondence
import ZilberPink.PeriodExcessBound
import ZilberPink.ABXCuts
import ZilberPink.ModelConjugation.Dimensions

/-!
# Horizontal codimension and motion of a match

Consider two systems of the same weight, on possibly different smooth
bases. A special enlargement of a match can move even when the match
is isolated on a prescribed input. On the external product its
codimension is at most the smaller horizontal dimension. If this is
less than the sum of the minimum codimensions of the two period fibers,
the enlargement has positive period dimension for both systems.
-/

namespace ZilberPink.Coordinates
open Set OrbitLoss
noncomputable section

namespace Variation
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

/-- A lower bound for the codimension of every algebraic member
of period dimension zero through the specified point. -/
def PeriodCodimAt (x : B.X) (p : ℤ) : Prop :=
  ∀ Z : Subvariety B.X, x ∈ (Z : Set B.X) → V.data.p Z = 0 → sdim Z + p ≤ sdim (whole B.X)

theorem exists_open_periodCodimAt :
    ∃ O : Set B.X, IsOpen O ∧ O.Nonempty ∧ ∀ x ∈ O, V.PeriodCodimAt (B := B) x (V.data.p (whole B.X)) := by
  obtain ⟨O, ho, hn, h⟩ := V.exists_open_fiber_bound B.smooth
  refine ⟨O, ho, hn, fun x hx Z hz hr => ?_⟩
  have := h Z ⟨x, hz, hx⟩
  omega

theorem periodCodimAt_of_positive (x : B.X)
    (h : ∀ Z : Subvariety B.X, x ∈ (Z : Set B.X) → 0 < sdim Z → 0 < V.data.p Z) :
    V.PeriodCodimAt (B := B) x (sdim (whole B.X)) := by
  intro Z hz hr
  by_contra! hd
  have := h Z hz (by omega)
  omega

end Variation

namespace WeightedVariation
variable {A B : ModelObj} {w : ℤ} (U : WeightedVariation A.M w) (V : WeightedVariation B.M w)
    {z x : A.X} {t y : B.X}
local notation "C" => A.product B
local notation "F" => A.M.regular_fst B.M
local notation "G" => A.M.regular_snd B.M
local notation "J" => WeightedVariation.V (U.externalPair (A := A) (B := B) V)
local notation "L" => WeightedVariation.pullback F U
local notation "R" => WeightedVariation.pullback G V
local notation "X" => whole A.X
local notation "Y" => whole B.X

/-- A strict joint loss at individually generic points identifies
both orbit dimensions when the two monodromy algebras are full
and have no nonzero proper rational ideals. -/
theorem simple_match
    (hf : U.V.FullMonodromyLie A.smooth z) (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))
    (hg : V.V.FullMonodromyLie B.smooth t) (ht : NoProperRationalIdeal (lieSpace (V.V.rational_algebraicMonodromy t)))
    (ha : U.V.pointOrbitRank x = U.V.data.a X) (hb : V.V.pointOrbitRank y = V.V.data.a Y)
    (hl : (J).pointOrbitRank ⟨x, y⟩ < U.V.pointOrbitRank x + V.V.pointOrbitRank y) :
    U.V.pointOrbitRank x = V.V.pointOrbitRank y ∧ U.OrbitMatch (A := A) (B := B) V x y := by
  let K := pullback (A.M.regular_const B.M y) V
  let T := pullback (B.M.regular_const A.M x) U
  have hu := PairLoss.simple_increment (B := A) U K hf hs ha
  change (J).pointOrbitRank ⟨x, y⟩ - V.V.pointOrbitRank y = 0 ∨
    (J).pointOrbitRank ⟨x, y⟩ - V.V.pointOrbitRank y = U.V.data.a X at hu
  have hv := PairLoss.simple_increment (B := B) V T hg ht hb
  have he : (V.plus T).V.data.a (point y) = (T.plus V).V.data.a (point y) :=
    T.V.directSum_rank_comm (B := B) V.V (V.weight.trans T.weight.symm) (point y)
  rw [Variation.domain_point, Variation.domain_point] at he
  rw [he] at hv
  change (J).pointOrbitRank ⟨x, y⟩ - U.V.pointOrbitRank x = 0 ∨
    (J).pointOrbitRank ⟨x, y⟩ - U.V.pointOrbitRank x = V.V.data.a Y at hv
  unfold OrbitMatch
  omega

private theorem codim_if_contracted {Z : Subvariety (A.product B).X}
    (hz : (⟨x, y⟩ : (A.product B).X) ∈ (Z : Set (A.product B).X))
    {p q : ℤ} (hp : U.V.PeriodCodimAt (B := A) x p) (hq : V.V.PeriodCodimAt (B := B) y q)
    (hu : (U.V.pullback F).data.p Z = 0) (hv : (V.V.pullback G).data.p Z = 0) :
    p + q ≤ sdim (whole (C).X) - sdim Z := by
  let S := (F).imageClosure Z
  let T := (G).imageClosure Z
  have hi : Z ≤ A.M.productVariety B.M S T :=
    fun _ h => ⟨subset_closure (mem_image_of_mem _ h), subset_closure (mem_image_of_mem _ h)⟩
  have hd : sdim Z ≤ sdim S + sdim T := ((sdim_strictMono (C).smooth.1).monotone hi).trans_eq
    (A.M.sdim_productVariety B.M S T)
  have he : sdim (whole (C).X) = sdim X + sdim Y :=
    (congrArg sdim (A.M.productVariety_whole B.M).symm).trans (A.M.sdim_productVariety B.M X Y)
  have hl := hp S (hi hz).1 ((U.V.pullback_period F A.smooth Z).symm.trans hu)
  have hr := hq T (hi hz).2 ((V.V.pullback_period G B.smooth Z).symm.trans hv)
  omega

/-- This geometric step uses neither simplicity nor fullness. -/
theorem exists_moving_match
    (ha : U.V.pointOrbitRank x = U.V.data.a X) (hb : V.V.pointOrbitRank y = V.V.data.a Y)
    (he : U.V.pointOrbitRank x = V.V.pointOrbitRank y) (hm : U.OrbitMatch (A := A) (B := B) V x y)
    {p q : ℤ} (hp : U.V.PeriodCodimAt (B := A) x p) (hq : V.V.PeriodCodimAt (B := B) y q)
    (hh : min (pointHorizontalRank (B := A) U.V x) (pointHorizontalRank (B := B) V.V y) < p + q) :
    ∃ Z : Subvariety (A.product B).X, (⟨x, y⟩ : (A.product B).X) ∈ (Z : Set (A.product B).X) ∧
      Z ∈ (J).data.special ∧ sdim (whole (C).X) - sdim Z ≤
        min (pointHorizontalRank (B := A) U.V x) (pointHorizontalRank (B := B) V.V y) ∧
      (J).data.a Z = U.V.pointOrbitRank x ∧ 0 < (U.V.pullback F).data.p Z ∧ 0 < (V.V.pullback G).data.p Z := by
  let b : (C).X := ⟨x, y⟩
  obtain ⟨Z, hZ, hbZ, hg⟩ := (J).exists_special_above (C).smooth.1 (point b)
  have hz : b ∈ (Z : Set (C).X) := hbZ rfl
  have hr : (J).data.a Z = U.V.pointOrbitRank x :=
    ((J).domain_eq_smooth (C).smooth hbZ hg.symm).symm.trans (((J).domain_point b).trans (Eq.trans hm he.symm))
  have hL : U.V.pointOrbitRank x ≤ (L).V.data.a Z := ((L).V.domain_isGreatest Z).2 ⟨b, hz, rfl⟩
  have hR : V.V.pointOrbitRank y ≤ (R).V.data.a Z := ((R).V.domain_isGreatest Z).2 ⟨b, hz, rfl⟩
  have hL' : (L).V.pointOrbitRank b = (L).V.data.a (whole (C).X) :=
    le_antisymm (hL.trans ((L).V.domain_mono (le_whole Z)))
      (((U.V.pullback_ranks F A.smooth _).2.le.trans (U.V.domain_mono (le_whole _))).trans_eq ha.symm)
  have hR' : (R).V.pointOrbitRank b = (R).V.data.a (whole (C).X) :=
    le_antisymm (hR.trans ((R).V.domain_mono (le_whole Z)))
      (((V.V.pullback_ranks G B.smooth _).2.le.trans (V.V.domain_mono (le_whole _))).trans_eq hb.symm)
  have hd : sdim (whole (C).X) - sdim Z ≤
      min (pointHorizontalRank (B := A) U.V x) (pointHorizontalRank (B := B) V.V y) :=
    pair_special_bound (B := C) (L).V (R).V ((L).weight.trans (R).weight.symm) b hZ hz hL' hR'
  have hl := ((MovingField.left (B := C) (L) (R)).equal_on (A := C) («Y»:=Z) (hr.le.trans hL)).2
  have ht := ((MovingField.right (B := C) (L) (R)).equal_on (A := C) («Y»:=Z) ((hr.trans he).le.trans hR)).2
  have hP : (U.V.pullback F).data.p Z = (V.V.pullback G).data.p Z := hl.symm.trans ht
  have hpos : 0 < (U.V.pullback F).data.p Z := by
    refine lt_of_le_of_ne (Int.natCast_nonneg _) fun h => ?_
    exact (hd.trans_lt hh).not_ge (codim_if_contracted U V hz hp hq h.symm (hP.symm.trans h.symm))
  exact ⟨Z, hz, hZ, hd, hr, hpos, hP ▸ hpos⟩

end WeightedVariation
end
end ZilberPink.Coordinates

/-!
## Period codimension along a closed input

Even if the input lies in the exceptional locus of the ambient
fiber-dimension test, its own period dimension bounds from below
the codimension of every contracted ambient subvariety through
a general point of the input.
-/

namespace ZilberPink.Coordinates
open Set ProjectiveModel
noncomputable section

/-- Intersect two subvarieties inside a smooth model. This applies
to each component, including components in the singular parts of
both subvarieties. -/
theorem ModelObj.dim_inter_component (B : ModelObj) {Y Z T : Subvariety B.X}
    (hT : T ∈ maximalMembers (inside ((Y : Set B.X) ∩ (Z : Set B.X)))) :
    sdim Y + sdim Z ≤ sdim (whole B.X) + sdim T := by
  let M := B.M
  letI := M.noetherian
  obtain ⟨D, hD, hnD, he⟩ := exists_component_isolation (Y.isClosed.inter Z.isClosed) hT
  obtain ⟨H, hH, hnH, hr⟩ := M.generic_immersedPlot_on T
  obtain ⟨x, hx, hxD, hxH⟩ := T.isIrreducible.2 _ _ hD.isOpen_compl hH.isOpen_compl (not_subset.mp hnD) (not_subset.mp hnH)
  obtain ⟨C⟩ := hr x hx hxH
  obtain ⟨L⟩ := B.smooth.2.immersedPlot x
  let b : M.Product M := ⟨x, x⟩
  let S := M.productVariety M Y Z
  let P := L.q ∘ M.chart L.j
  let F := fun y : M.Product M => P y.fst - P y.snd
  let Q := fun y : M.Product M => C.q (M.chart C.j y.fst)
  have hP : M.GermAnalytic P x := L.toLocalPlot.germAnalytic_parameters
  have hl := (M.regular_fst M).pull_germAnalytic (x := b) hP
  have hi := (M.regular_snd M).pull_germAnalytic (x := b) hP
  have hF : (M.segre M).GermAnalytic F b := hl.sub_vec hi
  have hQ : (M.segre M).GermAnalytic Q b :=
    (M.regular_fst M).pull_germAnalytic (x := b) C.toLocalPlot.germAnalytic_parameters
  have h₁ := (M.regular_fst M).preimage_near (y := b) L.recovers
  have h₂ := (M.regular_snd M).preimage_near (y := b) L.recovers
  have h₃ := (M.regular_fst M).preimage_near (y := b) ((M.near_of_isOpen hD.isOpen_compl hxD).and C.recovers)
  have hh : (M.segre M).Near b (fun y => y ∈ (S : Set (M.Product M)) → F y = F b → Q y = Q b → y = b) := by
    refine (h₁.and (h₂.and h₃)).mono fun y hy hyS hf hq => ?_
    have hp : P y.fst = P y.snd := sub_eq_zero.mp (hf.trans (sub_self _))
    have heq : y.fst = y.snd :=
      (hy.1 (mem_univ _)).2.symm.trans ((congrArg L.g hp).trans (hy.2.1 (mem_univ _)).2)
    have h : y.fst ∈ (T : Set B.X) := (he ⟨hyS.1, heq.symm ▸ hyS.2⟩).resolve_right hy.2.2.1
    have he' : y.fst = x := (hy.2.2.2 h).2.symm.trans ((congrArg C.g (hq.trans C.origin)).trans C.center)
    exact Product.ext he' (heq.symm.trans he')
  have hb : b ∈ (S : Set (M.Product M)) := hT.1 hx
  exact (M.add_sdim_le_product M Y Z).trans (sdim_le_of_isolated_cut hb hF hQ hh)

theorem Variation.exists_relative_open_periodCodimAt {B : ModelObj} {r : ℕ} (V : Variation B.M r)
    (Y : Subvariety B.X) :
    ∃ O : Set B.X, IsOpen O ∧ ((Y : Set B.X) ∩ O).Nonempty ∧
      ∀ x ∈ (Y : Set B.X) ∩ O, V.PeriodCodimAt (B := B) x (V.data.p Y) := by
  letI := B.M.noetherian
  obtain ⟨O, ho, hn, h⟩ := V.exists_relative_open_fiber_bound (B := B) Y
  refine ⟨O, ho, hn, fun x hx Z hz hr => ?_⟩
  obtain ⟨T, hT, ht⟩ := exists_maximal_inside (Y.isClosed.inter Z.isClosed)
    (show point x ∈ inside _ from singleton_subset_iff.mpr ⟨hx.1, hz⟩)
  have hd := B.dim_inter_component hT
  have he := h T (hT.1.trans inter_subset_left) ⟨x, ht rfl, hx.2⟩
  have hp := V.period_mono (show T ≤ Z from hT.1.trans inter_subset_right)
  omega

end
end ZilberPink.Coordinates

/-!
## Conjugation of moving matches

A match at individually maximal points extends to a special correspondence
with equal restricted monodromy ranks when the horizontal dimension
is small enough. Those three monodromy ranks, rather than the special
correspondence itself, transport under automorphisms fixing finitely
many coefficients.
-/

namespace ZilberPink.Coordinates.WeightedVariation
open Set OrbitLoss ModelConjugation
noncomputable section

variable {A B : ModelObj} {w : ℤ} (U : WeightedVariation A.M w) (V : WeightedVariation B.M w)
    {z x : A.X} {t y : B.X}
local notation "C" => A.product B
local notation "F" => A.M.regular_fst B.M
local notation "G" => A.M.regular_snd B.M
local notation "J" => WeightedVariation.V (U.externalPair (A := A) (B := B) V)
local notation "L" => WeightedVariation.pullback F U
local notation "R" => WeightedVariation.pullback G V
local notation "k" => U.V.data.a (whole A.X)
local notation "l" => V.V.data.a (whole B.X)

/-- The restricted monodromy of each projection realizes its entire
ambient orbit dimension. The joint restricted rank is no larger. -/
structure MonodromyAgreement (Z : Subvariety (A.product B).X) : Prop where
  left : (L).V.restrictedMonodromyRank (A := C) Z = k
  right : (R).V.restrictedMonodromyRank (A := C) Z = l
  joint : (J).restrictedMonodromyRank (A := C) Z ≤ min k l

section
variable {U V} {Z : Subvariety (A.product B).X}

theorem MonodromyAgreement.ranks (h : U.MonodromyAgreement V Z) :
    (L).V.data.a Z = k ∧ (R).V.data.a Z = l ∧ (J).data.a Z = k ∧ k = l := by
  have hl : (L).V.data.a Z = k := le_antisymm
    ((U.V.pullback_ranks F A.smooth Z).2.le.trans (U.V.domain_mono (le_whole _)))
    (h.left.symm.le.trans ((L).V.restrictedMonodromyRank_bounds (A := C) Z).2)
  have hr : (R).V.data.a Z = l := le_antisymm
    ((V.V.pullback_ranks G B.smooth Z).2.le.trans (V.V.domain_mono (le_whole _)))
    (h.right.symm.le.trans ((R).V.restrictedMonodromyRank_bounds (A := C) Z).2)
  have h₁ : k ≤ (J).data.a Z := hl.symm.le.trans ((MovingField.left (B := C) (L) (R)).orbit_le Z)
  have h₂ : l ≤ (J).data.a Z := hr.symm.le.trans ((MovingField.right (B := C) (L) (R)).orbit_le Z)
  have h₃ := (Variation.plus_monodromy_bounds (B := C) (L) (R) Z).2
  have hm : (J).data.a Z ≤ (J).restrictedMonodromyRank (A := C) Z :=
    sub_nonpos.mp (h₃.trans (add_nonpos (sub_nonpos.mpr (hl.trans h.left.symm).le)
      (sub_nonpos.mpr (hr.trans h.right.symm).le)))
  have h₄ := hm.trans h.joint
  exact ⟨hl, hr, le_antisymm (h₄.trans (min_le_left _ _)) h₁,
    le_antisymm (h₁.trans (h₄.trans (min_le_right _ _))) (h₂.trans (h₄.trans (min_le_left _ _)))⟩

theorem MonodromyAgreement.agreeOn (h : U.MonodromyAgreement V Z) : U.AgreeOn V Z := by
  obtain ⟨hl, hr, hj, he⟩ := h.ranks
  exact ⟨(hj.trans hl.symm).le, ((hj.trans he).trans hr.symm).le⟩

theorem MonodromyAgreement.points (h : U.MonodromyAgreement V Z) {b : (C).X}
    (hb : b ∈ (Z : Set (C).X)) :
    (J).pointOrbitRank b = U.V.pointOrbitRank b.fst ∧ (J).pointOrbitRank b = V.V.pointOrbitRank b.snd := by
  have hi : point b ≤ Z := singleton_subset_iff.mpr hb
  have hl := ((MovingField.left (B := C) (L) (R)).equal_on (A := C) (Y := Z) h.agreeOn.1).1 _ hi
  have hr := ((MovingField.right (B := C) (L) (R)).equal_on (A := C) (Y := Z) h.agreeOn.2).1 _ hi
  rw [Variation.domain_point, Variation.domain_point] at hl hr
  exact ⟨hl, hr⟩

end

theorem exists_monodromyAgreement
    (hf : U.V.FullMonodromyLie A.smooth z) (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))
    (hg : V.V.FullMonodromyLie B.smooth t) (ht : NoProperRationalIdeal (lieSpace (V.V.rational_algebraicMonodromy t)))
    (ha : U.V.pointOrbitRank x = k) (hb : V.V.pointOrbitRank y = l)
    (hl : (J).pointOrbitRank ⟨x, y⟩ < U.V.pointOrbitRank x + V.V.pointOrbitRank y)
    {p q : ℤ} (hp : U.V.PeriodCodimAt (B := A) x p) (hq : V.V.PeriodCodimAt (B := B) y q)
    (hh : min (pointHorizontalRank (B := A) U.V x) (pointHorizontalRank (B := B) V.V y) < p + q) :
    ∃ Z : Subvariety (A.product B).X, (⟨x, y⟩ : (A.product B).X) ∈ (Z : Set (A.product B).X) ∧
      Z ∈ (J).data.special ∧ U.MonodromyAgreement V Z := by
  obtain ⟨he, hm⟩ := U.simple_match (A := A) (B := B) V hf hs hg ht ha hb hl
  obtain ⟨Z, hz, hZ, _, hr, hP, hQ⟩ := U.exists_moving_match (A := A) (B := B) V ha hb he hm hp hq hh
  have h₁ : U.V.data.a ((F).imageClosure Z) = k := le_antisymm (U.V.domain_mono (le_whole _))
    ((U.V.domain_isGreatest _).2 ⟨x, subset_closure ⟨_, hz, rfl⟩, ha⟩)
  have h₂ : V.V.data.a ((G).imageClosure Z) = l := le_antisymm (V.V.domain_mono (le_whole _))
    ((V.V.domain_isGreatest _).2 ⟨y, subset_closure ⟨_, hz, rfl⟩, hb⟩)
  rw [U.V.pullback_period F A.smooth Z] at hP
  rw [V.V.pullback_period G B.smooth Z] at hQ
  refine ⟨Z, hz, hZ, ?_, ?_, ?_⟩
  · exact (U.V.pullback_restrictedMonodromyRank (A := A) (B := C) F Z).trans
      ((U.V.restricted_rank_of_simple hs h₁ hP).trans (hf.orbitFromMonodromy.at_point z))
  · exact (V.V.pullback_restrictedMonodromyRank (A := B) (B := C) G Z).trans
      ((V.V.restricted_rank_of_simple ht h₂ hQ).trans (hg.orbitFromMonodromy.at_point t))
  · exact ((J).restrictedMonodromyRank_bounds (A := C) Z).2.trans
      (le_min (hr.trans ha).le ((hr.trans he).trans hb).le)

/-- The fixed coefficients depend only on the two systems and models.
The matching points and their certified codimensions can vary freely. -/
theorem conjugate_external_of_horizontal
    (hf : U.V.FullMonodromyLie A.smooth z) (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))
    (hg : V.V.FullMonodromyLie B.smooth t) (ht : NoProperRationalIdeal (lieSpace (V.V.rational_algebraicMonodromy t))) :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (D : Action A σ) (E : Action B σ) (x : A.X) (y : B.X) (p q : ℤ),
      U.V.pointOrbitRank x = k → V.V.pointOrbitRank y = l →
      (J).pointOrbitRank ⟨x, y⟩ < U.V.pointOrbitRank x + V.V.pointOrbitRank y →
      U.V.PeriodCodimAt (B := A) x p → V.V.PeriodCodimAt (B := B) y q →
      min (pointHorizontalRank (B := A) U.V x) (pointHorizontalRank (B := B) V.V y) < p + q →
      (J).pointOrbitRank ⟨D.e x, E.e y⟩ = U.V.pointOrbitRank (D.e x) ∧
        (J).pointOrbitRank ⟨D.e x, E.e y⟩ = V.V.pointOrbitRank (E.e y) := by
  obtain ⟨S, hS⟩ := conjugate_dimensions (B := C) (J)
  obtain ⟨T, hT⟩ := invariant_monodromy (B := C) (L).V
  obtain ⟨W, hW⟩ := invariant_monodromy (B := C) (R).V
  obtain ⟨P, hP⟩ := parameters_map (C) A F
  obtain ⟨Q, hQ⟩ := parameters_map (C) B G
  refine ⟨S ∪ T ∪ W ∪ P ∪ Q, fun σ hσ D E x y p q ha hb hl hp hq hh => ?_⟩
  obtain ⟨⟨H⟩, hH⟩ := hS σ (fun c hc => hσ c (by simp [hc]))
  obtain ⟨Z, hz, _, hm⟩ := U.exists_monodromyAgreement (A := A) (B := B) V hf hs hg ht ha hb hl hp hq hh
  have h : U.MonodromyAgreement V (H.var Z) :=
    ⟨(hT σ (fun c hc => hσ c (by simp [hc])) H Z).trans hm.left,
     (hW σ (fun c hc => hσ c (by simp [hc])) H Z).trans hm.right,
     (hH H Z).1.trans_le hm.joint⟩
  let b : (C).X := ⟨x, y⟩
  have he : H.e b = ⟨D.e x, E.e y⟩ := ProjectiveModel.Product.ext
    (hP σ (fun c hc => hσ c (by simp [hc])) H D b)
    (hQ σ (fun c hc => hσ c (by simp [hc])) H E b)
  exact h.points (he ▸ (H.mem Z b).mpr hz)

theorem conjugate_pair_of_horizontal (U V : WeightedVariation B.M w) {z t : B.X}
    (hf : U.V.FullMonodromyLie B.smooth z) (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))
    (hg : V.V.FullMonodromyLie B.smooth t) (ht : NoProperRationalIdeal (lieSpace (V.V.rational_algebraicMonodromy t))) :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (D : Action B σ) (x : B.X) (p q : ℤ),
      U.V.pointOrbitRank x = U.V.data.a (whole B.X) → V.V.pointOrbitRank x = V.V.data.a (whole B.X) →
      (U.plus V).V.pointOrbitRank x < U.V.pointOrbitRank x + V.V.pointOrbitRank x →
      U.V.PeriodCodimAt (B := B) x p → V.V.PeriodCodimAt (B := B) x q →
      min (pointHorizontalRank (B := B) U.V x) (pointHorizontalRank (B := B) V.V x) < p + q →
      (U.plus V).V.pointOrbitRank (D.e x) = U.V.pointOrbitRank (D.e x) ∧
        (U.plus V).V.pointOrbitRank (D.e x) = V.V.pointOrbitRank (D.e x) := by
  obtain ⟨S, hS⟩ := U.conjugate_external_of_horizontal (A := B) (B := B) V hf hs hg ht
  exact ⟨S, fun σ hσ D x => hS σ hσ D D x x⟩

end
end ZilberPink.Coordinates.WeightedVariation
