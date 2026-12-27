import ZilberPink.MovingPeriods.HorizontalAnchors
import ZilberPink.Isolation.AlgebraicMatches

/-! # Full monodromy on a member through a maximal point -/

namespace ZilberPink.Coordinates.Variation
open Set
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) {z u : B.X} {S Y : Subvariety B.X}

/-- If the ambient monodromy Lie algebra is full and rationally
simple, a member of maximal orbit and positive period dimension
itself has full monodromy. -/
theorem restrictedFull_of_simple (hf : V.FullMonodromyLie B.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (V.rational_algebraicMonodromy z)))
    (hr : V.data.a S = V.data.a (whole B.X)) (hp : 0 < V.data.p S) :
    V.RestrictedFull (B := B) S := by
  let P := AnchorSpread.piece B S
  let T := V.pullback P.regular
  obtain ⟨x, hx, he⟩ := (T.domain_isGreatest (whole P.B.X)).1
  have hm : V.pointOrbitRank (P.val x) = V.data.a (whole B.X) := by
    change T.pointOrbitRank x = _
    rw [he, (V.pullback_ranks P.regular B.smooth _).2, P.image_of_whole, hr]
  have hG : V.genericGroup (P.val x) = T.genericGroup x := by
    rw [T.genericGroup_eq_of_max P.B.smooth (T.group_of_max_orbit_smooth P.B.smooth hx he),
      V.genericGroup_eq_of_max B.smooth (V.group_of_max_orbit_smooth B.smooth (mem_univ _) hm)]
    rfl
  have ht : 0 < T.data.p (whole P.B.X) := by rwa [V.pullback_period P.regular B.smooth _, P.image_of_whole]
  have hh := V.pullback_lie_eq_of_normalizes P.regular x (V.noProperRationalIdeal_at hs _) ht
    (fun _ h => (T.rational_algebraicMonodromy x).groupNormalizer_le (T.normalMonodromy_smooth P.B.smooth x (hG ▸ h)))
  exact (V.restrictedFull_iff P.regular P.image_of_whole x).mpr
    ((hh.trans (hf.at_point (P.val x))).trans (SetLike.coe_injective (congrArg lie hG)))

/-- All positive-dimensional members through this point vary. -/
def VariesAt (Y : Subvariety B.X) (u : B.X) : Prop :=
  ∀ S ≤ Y, u ∈ (S : Set B.X) → 0 < sdim S → 0 < V.data.p S

theorem variesAt_of_optimal (hx : u ∈ RankSections.optimalPoints V Y) : V.VariesAt (B := B) Y u := by
  intro S hs hu hd
  have ho := RankSections.relative_of_optimal (show u ∈ RankSections.optimalPoints V S from
    optimal_restrict hx (singleton_subset_iff.mpr hu) hs)
  have hi := CodimensionTest.relative_fiber V ho.1 ho.2
  rw [B.point_dim, V.period_point] at hi
  omega

theorem restrictedFull_through (hf : V.FullMonodromyLie B.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (V.rational_algebraicMonodromy z)))
    (hu : V.pointOrbitRank u = V.data.a (whole B.X)) (hv : V.VariesAt (B := B) Y u)
    (hS : S ≤ Y) (huS : u ∈ (S : Set B.X)) (hd : 0 < sdim S) : V.RestrictedFull (B := B) S :=
  V.restrictedFull_of_simple hf hs
    (le_antisymm (V.domain_mono (le_whole _)) (hu.symm.le.trans ((V.domain_isGreatest S).2 ⟨u, huS, rfl⟩)))
    (hv S hS huS hd)

end
end ZilberPink.Coordinates.Variation

/-!
## Counting bad maximal anchors

For simple full monodromy, generic estimates can be iterated on
each positive-dimensional exceptional member through a maximal
anchor where the period fibers are isolated. The residual
exceptional set consists of at most countably many points.
-/

namespace ZilberPink.Coordinates.Dominant
open Set WeightedVariation ModelConjugation RationalAdvance RankSections
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w) {z : B.X}
    (hf : W.V.FullMonodromyLie B.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (W.V.rational_algebraicMonodromy z)))

include hf hs in
/-- Outside a countable set of individual points, each marked
maximal fiber with no contracted member through it admits a
linear bound for all frozen optima on the second input.
The constant may depend on the mark. -/
theorem countable_bad_anchors (Y T : Subvariety B.X) :
    {u ∈ (Y : Set B.X) | W.V.pointOrbitRank u = W.V.data.a (whole B.X) ∧ W.V.VariesAt (B := B) Y u ∧
      ¬ ∃ C : ℕ, ∀ x ∈ optimalPoints (W.V.frozenPair u) T,
        lieDenominator (B := B) (W.V.frozenPair u) (point x) ≤ C * lieDenominator (B := B) W.V (point x)}.Countable := by
  letI := B.M.noetherian
  letI : WellFoundedLT (Subvariety B.X) := StrictMono.wellFoundedLT
    (f := fun S : Subvariety B.X => (⟨S, S.isClosed⟩ : TopologicalSpace.Closeds B.X)) (fun _ _ h => h)
  let K := {u : B.X | W.V.pointOrbitRank u = W.V.data.a (whole B.X) ∧ W.V.VariesAt (B := B) Y u ∧
    ¬ ∃ C : ℕ, ∀ x ∈ optimalPoints (W.V.frozenPair u) T,
      lieDenominator (B := B) (W.V.frozenPair u) (point x) ≤ C * lieDenominator (B := B) W.V (point x)}
  suffices ∀ S ≤ Y, ((S : Set B.X) ∩ K).Countable by exact this Y le_rfl
  intro S
  induction S using (wellFounded_lt (α := Subvariety B.X)).induction with
  | h S ih =>
    intro hS
    rcases ((S : Set B.X) ∩ K).eq_empty_or_nonempty with h|⟨u, hu, hr, hv, _⟩
    · rw [h]; exact countable_empty
    rcases (show point u ≤ S from singleton_subset_iff.mpr hu).eq_or_lt with he|hlt
    · rw [← he]; exact (countable_singleton u).mono inter_subset_left
    have hd := (B.point_dim u).symm.trans_lt (sdim_strictMono B.smooth.1 hlt)
    obtain ⟨C, E, hE, hp, _, hc⟩ := generic_bound W S T (W.V.restrictedFull_through hf hs hr hv hS hu hd)
    have hm : (⋃ P ∈ E, (P : Set B.X) ∩ K).Countable :=
      hE.biUnion fun P hP => ih P (hp P hP) ((hp P hP).le.trans hS)
    refine hm.mono fun x hx => ?_
    have hy : x ∈ locus E := by
      by_contra hn
      exact hx.2.2.2 ⟨C, (hc x ⟨hx.1, hn⟩).2⟩
    obtain ⟨P, hP, hx'⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion₂.mpr ⟨P, hP, hx', hx.2⟩

end
end ZilberPink.Coordinates.Dominant

/-!
## Full monodromy over the partner projection

A joint rank witness dominating the anchor space is optimal in the
rectangle. With full monodromy over the other projection, the joint
denominator is bounded by a multiple of the *anchor* denominator.
There is no simplicity or maximal rank condition on either mark.
-/

namespace ZilberPink.Coordinates.Dominant
open Set WeightedVariation ModelConjugation RationalAdvance RankSections HorizontalDimension
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w)
local notation "D" => B.product B
local notation "F" => B.M.regular_fst B.M
local notation "G" => B.M.regular_snd B.M
local notation "J" => WeightedVariation.V (W.externalPair (A := B) (B := B) W)

private theorem swapped (U V : WeightedVariation B.M w) :
    (U.plus V).V.data.e = (V.plus U).V.data.e := by
  funext Y
  rw [Variation.source_defect_sdim, Variation.source_defect_sdim]
  exact congrArg (· - sdim Y) (V.V.directSum_rank_comm U.V (U.weight.trans V.weight.symm) Y)

theorem partner_bound (S T : Subvariety B.X) :
    ∃ C : ℕ, ∀ u x : B.X, x ∈ optimalPoints (W.V.frozenPair u) T →
      ∀ Z ∈ inside (rectangle B S T), Secants.pair B u x ∈ (Z : Set (B.product B).X) →
      (F).imageClosure Z = S → (J).data.a Z = (W.V.frozenPair u).pointOrbitRank x →
      W.V.RestrictedFull (B := B) ((G).imageClosure Z) →
      lieDenominator (B := B) (W.plus (W.freeze u)).V (point x) ≤
        C * lieDenominator (B := B) W.V (point u) := by
  let L : WeightedVariation (D).M w := pullback F W
  let R : WeightedVariation (D).M w := pullback G W
  let K := (R.plus L).V
  obtain ⟨C, hC⟩ := linear_bound (B := D) R.V L.V (R.weight.trans L.weight.symm) (rectangle_closed S T)
  refine ⟨C, fun u x ho Z hZ hz hf hr hh => ?_⟩
  let z := Secants.pair B u x
  have hop : Z ∈ optima (L.plus R).V.data.e (inside (rectangle B S T)) :=
    (optimal_joint W ho hz hZ hf hr).1
  rw [swapped (B := D) L R] at hop
  have hw : R.V.RestrictedFull (B := D) Z := (W.V.pullback_restrictedFull (A := D) (B := B) G Z).mpr hh
  have h : lieDenominator (B := D) K Z ≤ C * lieDenominator (B := D) L.V Z :=
    hC Z (source_optima_subset_weak (B := D) K _ hop) hw
  have he (A : Subvariety (D).X) : (J).data.a A = K.data.a A :=
    R.V.directSum_rank_comm (B := D) L.V (L.weight.trans R.weight.symm) A
  have hi : K.data.a (point z) = K.data.a Z := by
    rw [← he, ← he, Variation.domain_point]
    exact hr.symm
  have hg := K.group_of_max_orbit_smooth (D).smooth hz ((K.domain_point z).symm.trans hi)
  have hj : point z ≤ Z := singleton_subset_iff.mpr hz
  have hg' : L.V.dimPointLie z = L.V.data.g Z := by
    have ha := (MovingField.right R L).increment (D).smooth hj
    have hb := L.V.domain_mono hj
    change (R.plus L).V.data.a (point z) = (R.plus L).V.data.a Z at hi
    have hc : L.V.data.a (point z) = L.V.data.a Z := by omega
    exact L.V.group_of_max_orbit_smooth (D).smooth hz ((L.V.domain_point z).symm.trans hc)
  let P := (W.plus (W.freeze u)).V.gradingProjector x
  let Q := W.V.gradingProjector u
  have h₁ : lieDenominator (B := D) K Z = lieDenominator (B := B) (W.plus (W.freeze u)).V (point x) :=
    (least_at_max (B := D) K hz hg P).unique (point_least (B := B) (W.plus (W.freeze u)).V x P)
  have h₂ : lieDenominator (B := D) L.V Z = lieDenominator (B := B) W.V (point u) :=
    (least_at_max (B := D) L.V hz hg' Q).unique (point_least (B := B) W.V u Q)
  rwa [h₁, h₂] at h

theorem finite_partners (S T : Subvariety B.X) (u : B.X) :
    {x ∈ optimalPoints (W.V.frozenPair u) T |
      ∃ Z ∈ inside (rectangle B S T), Secants.pair B u x ∈ (Z : Set (B.product B).X) ∧
        (F).imageClosure Z = S ∧ (J).data.a Z = (W.V.frozenPair u).pointOrbitRank x ∧
        W.V.RestrictedFull (B := B) ((G).imageClosure Z)}.Finite := by
  obtain ⟨C, hC⟩ := partner_bound W S T
  have hi : Function.Injective (fun x : B.X => point x) := fun _ _ eq =>
    singleton_injective (congrArg (fun Z : Subvariety B.X => (Z : Set B.X)) eq)
  have he : (W.V.frozenPair u).data.e = (W.plus (W.freeze u)).V.data.e :=
    swapped (B := B) (W.freeze u) W
  have h := finite_optima_denominator (W.plus (W.freeze u)).V T.isClosed (C * lieDenominator W.V (point u))
  refine (h.preimage hi.injOn).subset ?_
  rintro x ⟨hx, Z, hZ, hz, hf, hr, hh⟩
  refine ⟨?_, hC u x hx Z hZ hz hf hr hh⟩
  rw [← he]
  exact hx

end
end ZilberPink.Coordinates.Dominant

/-!
## Dominant witnesses from the arithmetic envelope

The projections of the arithmetic envelope of a pair dominate
the envelopes of the two marks. If the joint orbit dimension is
unchanged, a frozen optimal partner controls the dimension of
the pair envelope and gives a linear projector bound whenever
monodromy is full over the first envelope.
-/

namespace ZilberPink.Coordinates.Dominant
open Set WeightedVariation RationalAdvance RankSections ModelConjugation
noncomputable section

variable {B : ModelObj} (hb : B.M.StableOverAlgebraics) {w : ℤ} (W : WeightedVariation B.M w)
local notation "C" => B.product B
local notation "J" => WeightedVariation.V (W.externalPair (A := B) (B := B) W)
include hb in
theorem square_stable : (B.product B).M.StableOverAlgebraics :=
  B.M.stableOverAlgebraics_segre B.M hb hb
local notation "hC" => square_stable hb
local notation "F" => B.M.regular_fst B.M
local notation "G" => B.M.regular_snd B.M

private theorem projections (u x : B.X) :
    let Z := (hC).envelope (point (Secants.pair B u x))
    (F).imageClosure Z = hb.envelope (point u) ∧ (G).imageClosure Z = hb.envelope (point x) := by
  have hf (g : (C).X → B.X) (hg : (C).M.RegularInCharts B.M g)
      (he : ∀ σ y, g ((hC).act σ y) = hb.act σ (g y)) (t : (C).X) :
      hg.imageClosure ((hC).envelope (point t)) = hb.envelope (point (g t)) := by
    rw [hg.imageClosure_envelope (hC) hb he]
    apply congrArg hb.envelope
    apply SetLike.coe_injective
    change closure (g '' {t}) = {g t}
    rw [image_singleton, isClosed_singleton.closure_eq]
  exact ⟨hf _ F (fun σ y => congrArg ProjectiveModel.Product.fst (B.M.act_segre B.M hb hb σ y)) _,
    hf _ G (fun σ y => congrArg ProjectiveModel.Product.snd (B.M.act_segre B.M hb hb σ y)) _⟩

private theorem witness {u x : B.X} {Y : Subvariety B.X}
    (hy : hb.envelope (point x) ≤ Y)
    (hg : (J).envelopeGain (B := C) (hC) (point (Secants.pair B u x)) = 0) :
    let Z := (hC).envelope (point (Secants.pair B u x))
    Z ∈ inside (rectangle B (hb.envelope (point u)) Y) ∧
      (J).data.a Z = (W.V.frozenPair u).pointOrbitRank x := by
  obtain ⟨hf, hs⟩ := projections hb u x
  refine ⟨fun t ht => ⟨?_, hy ?_⟩, (sub_eq_zero.mp hg).trans ((J).domain_point _)⟩
  · rw [← hf]
    exact subset_closure ⟨t, ht, rfl⟩
  rw [← hs]
  exact subset_closure ⟨t, ht, rfl⟩

/-- A rank-preserving envelope of an optimal partner has dimension
at most the envelope dimension of the anchor. -/
theorem envelope_dimension {u x : B.X} {Y : Subvariety B.X}
    (hx : x ∈ optimalPoints (W.V.frozenPair u) Y) (hy : hb.envelope (point x) ≤ Y)
    (hg : (J).envelopeGain (B := C) (hC) (point (Secants.pair B u x)) = 0) :
    sdim (hb.envelope (point x)) ≤ sdim (hb.envelope (point u)) := by
  obtain ⟨hf, hs⟩ := projections hb u x
  obtain ⟨hz, he⟩ := witness hb W hy hg
  have hd := (optimal_joint W hx ((hC).le_envelope _ rfl) hz hf he).2
  rw [← hs, ← hd]
  exact (G).sdim_imageClosure_le _

/-- The constant can be chosen once for a whole prescribed
arithmetic envelope of the anchor. -/
theorem envelope_bound (S Y : Subvariety B.X) (hf : W.V.RestrictedFull (B := B) S) :
    ∃ N : ℕ, ∀ u x : B.X, hb.envelope (point u) = S → x ∈ optimalPoints (W.V.frozenPair u) Y →
      hb.envelope (point x) ≤ Y → (J).envelopeGain (B := C) (hC) (point (Secants.pair B u x)) = 0 →
      lieDenominator (B := B) (W.V.frozenPair u) (point x) ≤ N * lieDenominator (B := B) W.V (point x) := by
  obtain ⟨N, hN⟩ := dominant_bound W S Y hf
  refine ⟨N, fun u x hu hx hy hg => ?_⟩
  obtain ⟨hz, he⟩ := witness hb W hy hg
  rw [hu] at hz
  exact hN u x hx _ hz ((hC).le_envelope _ rfl) ((projections hb u x).1.trans hu) he

/-- No rank or monodromy hypothesis on the anchor is required. -/
theorem finite_envelope_partners (Y : Subvariety B.X) (u : B.X) :
    {x ∈ optimalPoints (W.V.frozenPair u) Y |
      hb.envelope (point x) ≤ Y ∧ W.V.RestrictedFull (B := B) (hb.envelope (point x)) ∧
      (J).envelopeGain (B := C) (hC) (point (Secants.pair B u x)) = 0}.Finite := by
  refine (finite_partners W (hb.envelope (point u)) Y u).subset ?_
  rintro x ⟨hx, hy, hh, hg⟩
  obtain ⟨hz, he⟩ := witness hb W hy hg
  obtain ⟨hf, hs⟩ := projections hb u x
  exact ⟨hx, _, hz, (hC).le_envelope _ rfl, hf, he, hs.symm ▸ hh⟩

end
end ZilberPink.Coordinates.Dominant
