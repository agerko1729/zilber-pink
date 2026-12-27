import ZilberPink.Isolation.CoveredDrops
import ZilberPink.ComparisonTensorBlocks
import ZilberPink.EAClasses
import ZilberPink.GlobalCounts.MemberFamilies

/-!
# Finitely many ambient members for a relative orbit dimension

Write the increment as the orbit dimension of a variation minus
that of a quotient. Suppose one can lift the quotient's projector
certificates, allowing exactly the extra rank at the point. On
each fixed closed input finitely many ambient members suffice for
all subvarieties with this property at a single generic mark.
-/

namespace ZilberPink.Coordinates.LinkCost
open Set GradingProjector RationalAdvance
noncomputable section
variable {B : ModelObj} {r t : ℕ} (J : Variation B.M r) (V : Variation B.M t)
local notation "Var" => Subvariety B.X

def increment (Z : Var) : ℤ := J.data.a Z - V.data.a Z

def marked (A : Set B.X) : Set Var :=
  {Z | ∃ x ∈ (Z : Set B.X), x ∈ A ∧ J.dimPointLie x = J.data.g Z}

/-- The cost bound may depend on the input bound. No growth rate
is required. The rank allowance is the point increment. -/
def LiftsAt (A : Set B.X) : Prop :=
  ∀ N : ℕ, ∃ K : ℕ, ∀ x ∈ A, ∀ s : ℤ, Cert V x N s → Cert J x K (s + increment J V (point x))

variable {J V} {A : Set B.X}

/-- The same finite list works for all marked members and all thresholds. -/
theorem LiftsAt.finite_list (h : LiftsAt J V A) (hq : J.LocalHodgeRepresentation V)
    {D : Set B.X} (hD : IsClosed D) :
    ∃ F : Set Var, F.Finite ∧ F ⊆ inside D ∧
      ∀ Z ∈ marked J A, Z ∈ inside D → ∃ T ∈ F, Z ≤ T ∧ increment J V T = increment J V Z := by
  apply finite_list_of_certificates J (marked J A) (fun Z T => increment J V T = increment J V Z) hD
  intro T _
  obtain ⟨K, hK⟩ := h (lieDenominator V T)
  refine ⟨K, ?_⟩
  rintro Z ⟨x, hx, ha, hg⟩ hz he
  have hi := hq.increment B.smooth (show point x ≤ Z from singleton_subset_iff.mpr hx)
  have hm := hq.increment B.smooth hz
  have hc := hK x ha _ (cert V (hz hx))
  refine ⟨x, hx, hg, hc.mono le_rfl ?_⟩
  unfold increment at he ⊢
  omega

/-- Finiteness is simultaneous in the increment. No restriction
on the arithmetic or optimal subvarieties of the quotient is needed. -/
theorem LiftsAt.finite_maximal (h : LiftsAt J V A) (hq : J.LocalHodgeRepresentation V)
    {D : Set B.X} (hD : IsClosed D) :
    (marked J A ∩ optima (increment J V) (inside D)).Finite := by
  obtain ⟨F, hf, hi, hF⟩ := h.finite_list hq hD
  refine hf.subset ?_
  rintro Z ⟨hZ, hz, ho⟩
  obtain ⟨T, ht, hzt, he⟩ := hF Z hZ hz
  rcases hzt.eq_or_lt with rfl | hl
  · exact ht
  exact ((ho T (hi ht) hl).ne he.symm).elim

/-- Inside the chosen ambient member the increment is constant
on all enlargements. The source defects then differ by a constant. -/
theorem LiftsAt.finite_optima (h : LiftsAt J V A) (hq : J.LocalHodgeRepresentation V)
    (hv : V.FiniteOptima) {D : Set B.X} (hD : IsClosed D) :
    (marked J A ∩ optima J.data.e (inside D)).Finite := by
  obtain ⟨F, hf, hi, hF⟩ := h.finite_list hq hD
  refine (hf.biUnion (fun T _ => hv _ T.isClosed)).subset ?_
  rintro Z ⟨hZ, hz, ho⟩
  obtain ⟨T, ht, hzt, he⟩ := hF Z hZ hz
  refine mem_iUnion₂.mpr ⟨T, ht, hzt, fun W hw hl => ?_⟩
  have hd := ho W (Subset.trans hw (hi ht)) hl
  have hh := hq.increment B.smooth (show W ≤ T from hw)
  unfold increment at he
  simp only [Variation.source_defect_sdim] at hd ⊢
  omega

/-- On maximal numerically atypical special subvarieties the loss
of increment need only reach the loss in period dimension. Equality
is allowed. There is no arithmetic hypothesis on the quotient. -/
theorem LiftsAt.finite_numerical (h : LiftsAt J V A) (hq : J.LocalHodgeRepresentation V) :
    {Z ∈ marked J A ∩ maximalMembers J.data.numerical |
      J.data.p (whole B.X) - J.data.p Z ≤ increment J V (whole B.X) - increment J V Z}.Finite := by
  refine (h.finite_maximal hq (whole B.X).isClosed).subset ?_
  rintro Z ⟨⟨hz, hm⟩, hi⟩
  refine ⟨hz, le_whole Z, fun W _ hl => ?_⟩
  have ha := V.domain_mono (le_whole W)
  have hd := sdim_strictMono B.smooth.1 hl
  have hg : J.data.δ (whole B.X) + J.data.p Z ≤ J.data.e W + sdim Z :=
    Data.numerical_gap (J.data_bounds B.smooth) hm hl
  rw [Variation.source_defect_sdim] at hg
  unfold Data.δ at hg
  unfold increment at hi ⊢
  omega

/-- A source version on every irreducible input. -/
theorem LiftsAt.finite_excessive (h : LiftsAt J V A) (hq : J.LocalHodgeRepresentation V) (Y : Var) :
    {Z ∈ marked J A ∩ maximalMembers {T : Var | T ≤ Y ∧ J.data.e T < J.data.e Y} |
      sdim Y - sdim Z ≤ increment J V Y - increment J V Z}.Finite := by
  refine (h.finite_maximal hq Y.isClosed).subset ?_
  rintro Z ⟨⟨hz, hm⟩, hi⟩
  refine ⟨hz, hm.1.1, fun W hW hl => ?_⟩
  have ha := V.domain_mono (show W ≤ Y from hW)
  have hd := sdim_strictMono B.smooth.1 hl
  have hg : J.data.e Y ≤ J.data.e W := le_of_not_gt (fun hh => hm.2 W ⟨hW, hh⟩ hl)
  simp only [Variation.source_defect_sdim] at hg
  unfold increment at hi ⊢
  omega

section Restricted
variable {w : ℤ} (U T : WeightedVariation B.M w)
local notation "P" => WeightedVariation.V (U.plus T)

/-- If the first variation has full monodromy upon restriction,
generic points supply the required lifts. No simplicity, neatness
or additivity hypothesis on the pair is used. -/
private theorem restricted_lift {D : Set B.X} (hD : IsClosed D) :
    ∃ A : Set B.X, LiftsAt (B := B) P T.V A ∧
      ∀ Z ∈ optima (P).data.e (inside D), U.V.RestrictedFull (B := B) Z → Z ∈ marked (B := B) P A := by
  let F := {Z ∈ optima (P).data.e (inside D) | U.V.RestrictedFull (B := B) Z}
  let A := {x : B.X | ∃ Z ∈ F, x ∈ (Z : Set B.X) ∧ (P).pointOrbitRank x = (P).data.a Z}
  refine ⟨A, ?_, ?_⟩
  · obtain ⟨C,e,h⟩ := cert_on_weak (B := B) U T hD
    refine fun N => ⟨C * (1 + N)^e, ?_⟩
    rintro x ⟨Z, ⟨hZ, hf⟩, hx, he⟩ s hs
    have hi := (MovingField.right (B := B) U T).increment B.smooth
      (show point x ≤ Z from singleton_subset_iff.mpr hx)
    have ht := (T.V.domain_isGreatest Z).2 ⟨x, hx, rfl⟩
    simp only [Variation.domain_point] at hi
    have hu := h Z (HorizontalDimension.source_optima_subset_weak (B := B) (P) _ hZ) hf x hx (by omega) N s hs
    simpa [increment, Variation.domain_point, ← add_sub_assoc] using hu
  intro Z hZ hf
  obtain ⟨x, hx, he⟩ := ((P).domain_isGreatest Z).1
  exact ⟨x, hx, ⟨Z, ⟨hZ, hf⟩, hx, he⟩, (P).group_of_max_orbit_smooth B.smooth hx he⟩

theorem finite_restricted_optima (ht : T.V.FiniteOptima) {D : Set B.X} (hD : IsClosed D) :
    {Z ∈ optima (P).data.e (inside D) | U.V.RestrictedFull (B := B) Z}.Finite := by
  obtain ⟨A, ha, hh⟩ := restricted_lift (B := B) U T hD
  exact (ha.finite_optima (MovingField.right (B := B) U T) ht hD).subset fun Z h =>
    ⟨hh Z h.1 h.2, h.1⟩

theorem finite_restricted_numerical :
    let E := whole B.X
    {Z ∈ maximalMembers (P).data.numerical | U.V.RestrictedFull (B := B) Z ∧
      (P).data.p E - (P).data.p Z ≤ increment (B := B) P T.V E - increment (B := B) P T.V Z}.Finite := by
  intro E
  obtain ⟨A, ha, hh⟩ := restricted_lift (B := B) U T E.isClosed
  refine (ha.finite_numerical (MovingField.right (B := B) U T)).subset ?_
  rintro Z ⟨h, hf, hp⟩
  have hz := Data.numerical_maximal_optimal ((P).data_bounds B.smooth) h
  exact ⟨⟨hh Z ⟨le_whole _, fun W _ => hz.2 W (mem_univ _)⟩ hf, h⟩, hp⟩

end Restricted

end
end ZilberPink.Coordinates.LinkCost

namespace ZilberPink.Coordinates.OrbitLoss
open LinkCost IrreducibleFactors
noncomputable section
variable {B : ModelObj} (U V : WeightedVariation B.M 0) (Y : Subvariety B.X) {z : B.X}

/-- The first factor has full rationally simple monodromy. The partner and its losses are unrestricted. -/
theorem coveredPair_liftsAt (hf : FullSimple (B := B) z U) :
    LiftsAt (B := B) (U.plus V).V V.V {x | CoveredPair (B := B) U V Y x} := by
  obtain ⟨C, e, h⟩ := coveredPair_lift (B := B) U V Y hf
  refine fun N => ⟨C * (1 + N)^e, fun x hx s hs => ?_⟩
  simpa [increment, Variation.domain_point, ← add_sub_assoc] using h x hx N s hs

theorem finite_covered_numerical (hf : FullSimple (B := B) z U) :
    let J := (U.plus V).V
    let E := whole B.X
    {Z ∈ marked (B := B) J {x | CoveredPair (B := B) U V Y x} ∩ maximalMembers J.data.numerical |
      J.data.p E - J.data.p Z ≤ increment (B := B) J V.V E - increment (B := B) J V.V Z}.Finite :=
  (coveredPair_liftsAt U V Y hf).finite_numerical (MovingField.right (B := B) U V)

end
end ZilberPink.Coordinates.OrbitLoss

/-!
# Restricted monodromy on endomorphisms of the first summand

In any common weight, passing to the two endomorphism variations
preserves the joint orbit dimension, period dimension and special
members. Thus the relative finiteness tests can require fullness on
the endomorphisms of the first summand, where scalars act trivially.
-/

namespace ZilberPink.Coordinates.LinkCost
open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} (U V : WeightedVariation B.M w)
local notation "P" => WeightedVariation.V (U.plus V)
local notation "L" => PureSlot.End (PureSlot.mk U.r U.V)
local notation "R" => PureSlot.End (PureSlot.mk V.r V.V)
local notation "Q" => WeightedVariation.V (WeightedVariation.plus L R)

private theorem blocks_point (x : B.X) : (Q).pointOrbitRank x = (P).pointOrbitRank x := by
  have hU := (U.V.polarized x x (U.V.covers x)).basis
  have hV := (V.V.polarized x x (V.V.covers x)).basis
  let F := (JointFrame.single (P).weight U.V.label (U.V.H x x) hU).plus
    (JointFrame.single (P).weight V.V.label (V.V.H x x) hV)
  have hr : (Q).pointOrbitRank x = F.orbitRank := F.endOrbitRank
  have ht : F.torus = torusOperator (P).weight (P).label ((P).H x x) :=
    funext fun z => (HodgeSum.torus_block _ _ _ hU hV z).symm
  have he := (congrArg torusHull ht).trans
    (torusHull_torusOperator _ _ ((P).polarized x x ((P).covers x)).basis)
  have hl : lieSpace (rational_torusHull F.torus_ne) = (P).pointLieSpace x :=
    SetLike.coe_injective (congrArg lie he)
  rw [hr, JointFrame.orbitRank, hl]
  rfl

private theorem blocks_orbit (Z : Subvariety B.X) : (Q).data.a Z = (P).data.a Z := by
  have h := (Q).domain_isGreatest Z
  rw [funext (blocks_point U V)] at h
  exact h.unique ((P).domain_isGreatest Z)

private theorem blocks_period (Z : Subvariety B.X) : (Q).data.p Z = (P).data.p Z := by
  have h : (P).endomorphisms.LocalHodgeRepresentation (Q) :=
    (U.V.end_directSum_subobject V.V (U.weight.trans V.weight.symm)).quotient.representation
  have ha := ((P).endomorphisms_orbit Z).trans (blocks_orbit U V Z).symm
  exact (h.equal_on (A := B) ha.le).2.symm.trans ((P).endomorphisms_period Z)

/-- The partner needs finite source optima. Fullness is tested
only for the first endomorphism variation on the member. -/
theorem finite_end_restricted_optima (hv : V.V.FiniteOptima) {D : Set B.X} (hD : IsClosed D) :
    {Z ∈ optima (P).data.e (inside D) | U.V.endomorphisms.RestrictedFull (B := B) Z}.Finite := by
  have he : (Q).data.e = (P).data.e :=
    funext fun Z => congrArg (· - sdim Z) (blocks_orbit U V Z)
  rw [← he]
  exact finite_restricted_optima (B := B) (L) (R) (V.V.endomorphisms_finiteOptima.mpr hv) hD

/-- The numerical test needs no finiteness premise on the partner. -/
theorem finite_end_restricted_numerical :
    let E := whole B.X
    {Z ∈ maximalMembers (P).data.numerical | U.V.endomorphisms.RestrictedFull (B := B) Z ∧
      (P).data.p E - (P).data.p Z ≤ increment (B := B) P V.V E - increment (B := B) P V.V Z}.Finite := by
  intro E
  have hs : (Q).data.special = (P).data.special :=
    (Q).special_eq_of_orbit_shift B.smooth (c := 0) fun Z => by rw [blocks_orbit, add_zero]
  have hn : (Q).data.numerical = (P).data.numerical := by
    unfold Data.numerical Data.δ
    rw [hs, funext (blocks_orbit U V), funext (blocks_period U V)]
    rfl
  have hi : increment (B := B) Q (R).V = increment (B := B) P V.V :=
    funext fun Z => congrArg₂ (· - ·) (blocks_orbit U V Z) (V.V.endomorphisms_orbit Z)
  rw [← hn, ← hi, ← funext (blocks_period U V)]
  exact finite_restricted_numerical (B := B) (L) (R)

local notation "C" => B.product B
local notation "F" => WeightedVariation.pullback (B.M.regular_fst B.M) U
local notation "G" => WeightedVariation.pullback (B.M.regular_snd B.M) V
local notation "T" => WeightedVariation.V (U.externalPair (A := B) (B := B) V)

/-- Transfer the curve intersection test on the two endomorphism
variations to the original pair in any common weight. -/
theorem finite_end_curve_intersections {z : B.X}
    (hf : OrbitLoss.FullSimple (B := B) z (L)) (Y : Subvariety B.X)
    (hi : V.V.data.a Y < (P).data.a Y) (hd : sdim Y ≤ 1) (ha : 1 < U.V.data.a (whole B.X)) :
    {x : B.X | ∃ Z : Subvariety (C).X, Z ∈ inside (Dominant.rectangle B Y Y) ∧
      (⟨x, x⟩ : (C).X) ∈ (Z : Set (C).X) ∧ 0 < (F).V.data.p Z ∧
      (F).V.data.a Z = U.V.data.a (whole B.X) ∧
      (T).data.a Z < U.V.data.a (whole B.X) + (G).V.data.a Z}.Finite := by
  have hb := U.V.endomorphisms_orbit (whole B.X)
  have h := OrbitLoss.finite_curve_intersections (B := B) (L) (R) Y hf
    ((V.V.endomorphisms_orbit Y).trans_lt (hi.trans_eq (blocks_orbit U V Y).symm))
    hd (ha.trans_eq hb.symm)
  refine h.subset ?_
  rintro x ⟨Z, hZ, hx, hp, hm, hl⟩
  refine ⟨Z, hZ, hx, hp.trans_eq ((F).V.endomorphisms_period Z).symm,
    ((F).V.endomorphisms_orbit Z).trans (hm.trans hb.symm), ?_⟩
  exact (blocks_orbit (B := C) (F) (G) Z).trans_lt
    (hl.trans_eq (congrArg₂ (· + ·) hb ((G).V.endomorphisms_orbit Z)).symm)

end
end ZilberPink.Coordinates.LinkCost
