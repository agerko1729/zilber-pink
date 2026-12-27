import ZilberPink.Isolation.UncoveredPairs
import ZilberPink.MovingPeriods.MovingLinks
import ZilberPink.MovingPeriods.PeriodDepth

/-!
# Nondensity of links with a horizontal gap

Only the first member of each ordered pair needs full and
rationally simple monodromy. At a link of maximal first rank, sufficiently large
combined period depth gives a moving quotient. The second inequality
gives a bounded grading projector certificate. If the pair has
positive generic orbit increment over the partner on the input, the
certificate has strictly smaller rank than the input.

The proof needs neither generic additivity nor individual maximal
rank for the partner. The open set is simultaneous for any finite
family of ordered pairs. On a curve the excluded set is finite.
This also gives finiteness of diagonal intersections with moving
correspondences of first orbit rank at least two, without a horizontal gap.
Finally we determine level and loss constraints on the numerical test.
-/

namespace ZilberPink.Coordinates.OrbitLoss
open Set WeightedVariation IrreducibleFactors Dominant
open private relative_all from ZilberPink.Isolation.ExcludedPairs
noncomputable section

variable {B : ModelObj} {z : B.X}
local notation "W" => WeightedVariation B.M 0
local notation "E" => whole B.X

variable (U V : WeightedVariation B.M 0) (Y : Subvariety B.X)
local notation "J" => WeightedVariation.V (U.plus V)

/-- The partner rank can drop. Compare the orbit increment of
the pair over the partner at the point with that on Y. -/
def coveredDrops : Set B.X :=
  {x ∈ (Y : Set B.X) | CoveredPair (B := B) U V Y x ∧
    (J).pointOrbitRank x - V.V.pointOrbitRank x < (J).data.a Y - V.V.data.a Y}

theorem coveredDrops_bound (hf : FullSimple (B := B) z U) :
    GradingProjector.Bound (B := B) (J) Y (coveredDrops (B := B) U V Y) := by
  obtain ⟨N, hN⟩ := coveredPair_cert (B := B) U V Y hf
  refine ⟨N, ?_⟩
  rintro x ⟨hx, hc, he⟩
  exact (hN x hx hc).mono le_rfl (by omega)

/-- The first inequality ensures that the dependence is new on Y.
Period depth can exceed period dimension on a proper input. -/
def horizontalQuotients : Set B.X :=
  {x ∈ (Y : Set B.X) | V.V.data.a Y < (J).data.a Y ∧
    U.V.pointOrbitRank x = U.V.data.a E ∧
    (J).pointOrbitRank x < U.V.pointOrbitRank x + V.V.pointOrbitRank x ∧
    genericHorizontalRank (B := B) V.V < U.V.periodDepth (B := B) Y + V.V.periodDepth (B := B) Y ∧
    min (genericHorizontalRank (B := B) V.V)
      (genericHorizontalRank (B := B) U.V + (V.V.data.a E - V.V.pointOrbitRank x)) < U.V.data.a E}

theorem horizontalQuotients_covered (hf : FullSimple (B := B) z U) {x : B.X}
    (hu : U.V.PeriodCodimAt (B := B) x (U.V.periodDepth (B := B) Y))
    (hv : V.V.PeriodCodimAt (B := B) x (V.V.periodDepth (B := B) Y))
    (hx : x ∈ horizontalQuotients (B := B) U V Y) : x ∈ coveredDrops (B := B) U V Y := by
  obtain ⟨hy, ha, hm, hl, hd, hh⟩ := hx
  have h := MovingLink.of_horizontal (A := B) (B := B) U V hf.1 hf.2 hm hl hu hv hd
  have he : (J).pointOrbitRank x = V.V.pointOrbitRank x := h.orbitMatch
  exact ⟨hy, CoveredPair.of_movingLink (B := B) U V Y x h hh, by omega⟩

private theorem open_avoids_quotient (hf : FullSimple (B := B) z U) :
    ∃ O : Set B.X, IsOpen O ∧ ((Y : Set B.X) ∩ O).Nonempty ∧
      ∀ x ∈ (Y : Set B.X) ∩ O,
        x ∉ coveredDrops (B := B) U V Y ∧ x ∉ horizontalQuotients (B := B) U V Y := by
  let D := closure (coveredDrops (B := B) U V Y)
  have ho : IsOpen Dᶜ := isClosed_closure.isOpen_compl
  have hn : ((Y : Set B.X) ∩ Dᶜ).Nonempty :=
    not_subset.mp ((coveredDrops_bound U V Y hf).nonDense (fun _ hx => hx.1))
  obtain ⟨P, hp, hnP, hP⟩ := U.V.generic_contracted_codimension (B := B) Y
  obtain ⟨Q, hq, hnQ, hQ⟩ := V.V.generic_contracted_codimension (B := B) Y
  have ht := Y.isIrreducible.2 _ _ hp hq hnP hnQ
  refine ⟨Dᶜ ∩ (P ∩ Q), ho.inter (hp.inter hq), Y.isIrreducible.2 _ _ ho (hp.inter hq) hn ht, ?_⟩
  rintro x ⟨hx, hd, hxP, hxQ⟩
  have hc : x ∉ coveredDrops (B := B) U V Y := fun h => hd (subset_closure h)
  exact ⟨hc, fun h => hc (horizontalQuotients_covered U V Y hf (hP x ⟨hx, hxP⟩).1 (hQ x ⟨hx, hxQ⟩).1 h)⟩

/-- A finite family may use different first factors, partners and
reference points. -/
theorem proper_closed_quotients {I : Type} [Finite I] (P Q : I → W)
    (hf : ∀ i, ∃ t : B.X, FullSimple (B := B) t (P i)) :
    ∃ D : Set B.X, IsClosed D ∧ D ⊂ (Y : Set B.X) ∧ ∀ i,
      coveredDrops (B := B) (P i) (Q i) Y ∪ horizontalQuotients (B := B) (P i) (Q i) Y ⊆ D := by
  obtain ⟨O, ho, ⟨x, hx, hxO⟩, hO⟩ := relative_all (B := B) (Y := Y) fun (i : I) =>
    open_avoids_quotient (P i) (Q i) Y (hf i).choose_spec
  refine ⟨(Y : Set B.X) \ O, Y.isClosed.sdiff ho, ssubset_of_subset_of_ne diff_subset ?_, ?_⟩
  · intro he
    exact (he.ge hx).2 hxO
  rintro i y (hc | hh)
  · exact ⟨hc.1, fun hy => (hO y ⟨hc.1, hy⟩ i).1 hc⟩
  · exact ⟨hh.1, fun hy => (hO y ⟨hh.1, hy⟩ i).2 hh⟩

/-- Finiteness of all such links on any irreducible curve in the
ambient model, including singular curves. -/
theorem finite_curve_quotients {I : Type} [Finite I] (P Q : I → W)
    (hf : ∀ i, ∃ t : B.X, FullSimple (B := B) t (P i)) (hd : sdim Y ≤ 1) :
    (⋃ i, coveredDrops (B := B) (P i) (Q i) Y ∪ horizontalQuotients (B := B) (P i) (Q i) Y).Finite := by
  obtain ⟨D, hD, hY, hi⟩ := proper_closed_quotients Y P Q hf
  exact (B.M.finite_proper_curve hd hD hY.le hY.not_ge).subset (iUnion_subset hi)

/-! ## Diagonal intersections with moving correspondences -/

local notation "C" => B.product B
local notation "L" => WeightedVariation.pullback (B.M.regular_fst B.M) U
local notation "R" => WeightedVariation.pullback (B.M.regular_snd B.M) V
local notation "T" => WeightedVariation.V (U.externalPair (A := B) (B := B) V)

/-- The rank condition is generic on the correspondence. Both
individual ranks can fall at its intersection with the diagonal. -/
theorem correspondence_covered (hf : FullSimple (B := B) z U)
    (hi : V.V.data.a Y < (J).data.a Y) {Z : Subvariety (C).X}
    (hZ : Z ∈ inside (rectangle B Y Y)) (hp : 0 < (L).V.data.p Z)
    (ha : (L).V.data.a Z = U.V.data.a E) (hl : (T).data.a Z < U.V.data.a E + (R).V.data.a Z)
    (hc : 2 * sdim Y - sdim Z < U.V.data.a E) {x : B.X}
    (hx : (⟨x, x⟩ : (C).X) ∈ (Z : Set (C).X)) : x ∈ coveredDrops (B := B) U V Y := by
  have h := CoveredPair.of_correspondence U V Y x hf hZ hx hp ha hl hc
  obtain ⟨t, ht, hm⟩ := ((T).domain_isGreatest Z).1
  have hu := ((MovingField.left (B := C) (L) (R)).max_of_max (C).smooth ht hm).trans ha
  have hv := (MovingField.right (B := C) (L) (R)).max_of_max (C).smooth ht hm
  have he : (T).pointOrbitRank t = (R).V.pointOrbitRank t :=
    OrbitMatch.of_simple (A := B) (B := B) U V hf.1 hf.2
      (x := t.fst) (y := t.snd) hu (hm.trans_lt (hl.trans_eq (congrArg₂ (· + ·) hu hv).symm))
  have hq := ((MovingField.right (B := C) (L) (R)).equal_on (A := C)
    (hm.symm.trans (he.trans hv)).le).1 (point ⟨x, x⟩) (singleton_subset_iff.mpr hx)
  rw [Variation.domain_point, Variation.domain_point] at hq
  change (J).pointOrbitRank x = V.V.pointOrbitRank x at hq
  exact ⟨(hZ hx).1, h, by omega⟩

/-- One finite set works for every correspondence in the square of
the curve with a moving, maximal first projection and a dependent
partner. There is no bound on the degrees of the correspondences. -/
theorem finite_curve_intersections (hf : FullSimple (B := B) z U)
    (hi : V.V.data.a Y < (J).data.a Y) (hd : sdim Y ≤ 1) (ha : 1 < U.V.data.a E) :
    {x : B.X | ∃ Z : Subvariety (C).X, Z ∈ inside (rectangle B Y Y) ∧ (⟨x, x⟩ : (C).X) ∈ (Z : Set (C).X) ∧
      0 < (L).V.data.p Z ∧ (L).V.data.a Z = U.V.data.a E ∧
      (T).data.a Z < U.V.data.a E + (R).V.data.a Z}.Finite := by
  refine (finite_curve_quotients Y (fun _ : Unit => U) (fun _ => V) (fun _ => ⟨z, hf⟩) hd).subset ?_
  rintro x ⟨Z, hZ, hx, hp, hm, hl⟩
  have hc : 2 * sdim Y - sdim Z < U.V.data.a E := by
    have hb : 0 < sdim Z := hp.trans_le ((L).V.period_le_sdim Z)
    omega
  exact mem_iUnion.mpr ⟨(), .inl (correspondence_covered U V Y hf hi hZ hp hm hl hc hx)⟩

end
end ZilberPink.Coordinates.OrbitLoss

/-! ## Necessary conditions for the horizontal gap -/

namespace ZilberPink.Coordinates.OrbitLoss
open Set WeightedVariation RationalAdvance JointCentralizer
open private horizontal_bounds from ZilberPink.MovingPeriods.Horizontal
open private horizontal_left_kernel from ZilberPink.MovingPeriods.HorizontalGaps
noncomputable section
variable {B : ModelObj} {w : ℤ} (U V : WeightedVariation B.M w)
local notation "W" => Variation.directSum V.V U.V (V.weight.trans U.weight.symm)

private theorem horizontal_increment (x : B.X) :
    pointHorizontalRank (B := B) U.V x - pointHorizontalRank (B := B) V.V x ≤
      (V.plus U).V.pointOrbitRank x - V.V.pointOrbitRank x := by
  let H := (W).pointLieSpace x
  have hb : Blocks H := fun _ ht => V.V.directSum_lie_block U.V (V.weight.trans U.weight.symm) x ht
  have hg := (W).grade_mem_markedLie ((W).covers x)
  have h := (horizontal_bounds V.V U.V (V.weight.trans U.weight.symm) x hb
    (fun _ hy => ((W).markedGroup_rational ((W).covers x)).commutator_mem_lie hg hy)).2.1
  obtain ⟨_, _, hr, _⟩ := (PairGain.right_chart V U x).projection (V.weight.trans U.weight.symm)
  change H.map (HodgeSum.projRight V.r U.r).l = U.V.pointLieSpace x at hr
  rw [hr] at h
  change pointHorizontalRank (B := B) U.V x ≤ pointHorizontalRank (B := B) (W) x at h
  let K := H ⊓ (HodgeSum.projLeft V.r U.r).l.ker
  have hk : Filtered.rank (parabolicSpace (W).label ((W).H x x)) K =
      (V.plus U).V.pointOrbitRank x - V.V.pointOrbitRank x :=
    (((PairGain.left_chart V U x).projection rfl).increment ((W).covers x)).symm
  have ht : horizontalRank (W).label ((W).H x x) K ≤
      (V.plus U).V.pointOrbitRank x - V.V.pointOrbitRank x :=
    (Filtered.rank_mono _ inf_le_left).trans_eq hk
  rw [horizontal_left_kernel] at ht
  omega

local notation "E" => whole B.X
local notation "α" => U.V.data.a E
local notation "β" => V.V.data.a E
local notation "h₁" => genericHorizontalRank (B := B) U.V
local notation "h₂" => genericHorizontalRank (B := B) V.V

/-- The horizontal rank and its complement in the orbit rank
are separately bounded by the corresponding ranks of the partner. -/
theorem generic_horizontal_quotient {x : B.X} (hu : U.V.pointOrbitRank x = α)
    (he : (U.plus V).V.pointOrbitRank x = V.V.pointOrbitRank x) :
    h₁ ≤ h₂ ∧ α - h₁ ≤ β - h₂ := by
  have hj : (V.plus U).V.data.a (point x) = (U.plus V).V.data.a (point x) :=
    U.V.directSum_rank_comm (B := B) V.V (V.weight.trans U.weight.symm) (point x)
  rw [Variation.domain_point, Variation.domain_point, he] at hj
  have hp := horizontal_increment (B := B) U V x
  have hq := horizontal_increment (B := B) V U x
  have hu' := horizontal_eq_generic U.V hu
  have hv := horizontal_drop_le (B := B) V.V x
  have hv' : pointHorizontalRank (B := B) V.V x ≤ h₂ := by
    rw [← horizontal_genericGroup V.V x]
    refine Filtered.rank_mono _ (inf_le_inf_right _ ?_)
    let G := V.V.rational_genericGroup B.smooth x
    exact lieSpace_mono (V.V.markedGroup_rational (V.V.covers x)) G
      (pointGroup_le _ _ _ G (V.V.torus_subset_genericGroup x))
  omega

/-- The strict gap requires both systems to have adjoint level
greater than one, even when the partner is reducible. -/
theorem higher_of_quotient_gap {x : B.X} (hu : U.V.pointOrbitRank x = α)
    (he : (U.plus V).V.pointOrbitRank x = V.V.pointOrbitRank x)
    (hh : min h₂ (h₁ + (β - V.V.pointOrbitRank x)) < α) :
    ¬ LevelAtMostOne (B := B) U.V ∧ ¬ LevelAtMostOne (B := B) V.V := by
  have h := generic_horizontal_quotient U V hu he
  have hv := (V.V.domain_isGreatest E).2 ⟨x, mem_univ _, rfl⟩
  have ht (P : WeightedVariation B.M w) (hl : LevelAtMostOne (B := B) P.V) :
      genericHorizontalRank (B := B) P.V = P.V.data.a E := by
    rw [← horizontal_genericGroup P.V x, horizontalRank,
      inf_eq_left.mpr ((level_one_iff_horizontal (B := B) P.V x).mp hl)]
    exact (P.V.domain_eq_generic_rank x).symm
  exact ⟨fun hn => by have := ht U hn; omega, fun hn => by have := ht V hn; omega⟩

end

open IrreducibleFactors PairLoss
open private excess_of_minimal from ZilberPink.Isolation.Selection
noncomputable section
variable {B : ModelObj} {U V : WeightedVariation B.M 0} {z x : B.X}
    {H : Finset (WeightedVariation B.M 0)} {Y : Subvariety B.X}

/-- On a minimally selected low input the partner is either maximal
or loses at least two and at most the dimension of the input. In
particular the numerical test has no mixed case on selected curves. -/
theorem isolated_quotient_loss (hf : ∀ T ∈ H, NeatFactor (B := B) z T)
    (hu : U ∈ H) (hv : V ∈ H) (hne : U ≠ V)
    (hr : (sum H.toList).V.data.a Y = (sum H.toList).V.data.a (whole B.X))
    (hx : x ∈ isolatedLow (B := B) H Y) (hh : x ∈ horizontalQuotients (B := B) U V Y) :
    V.V.pointOrbitRank x = V.V.data.a (whole B.X) ∨
      (2 ≤ V.V.data.a (whole B.X) - V.V.pointOrbitRank x ∧
        V.V.data.a (whole B.X) - V.V.pointOrbitRank x ≤ sdim Y) := by
  obtain ⟨_, _, hm, hl, _, hd⟩ := hh
  have he : (U.plus V).V.pointOrbitRank x = V.V.pointOrbitRank x :=
    OrbitMatch.of_simple (A := B) (B := B) U V (hf U hu).full (hf U hu).simple hm hl
  have hv' := (higher_of_quotient_gap U V hm he hd).2
  have h₁ : V.V.data.a (whole B.X) - V.V.pointOrbitRank x ≠ 1 :=
    fun h => hv' (level_of_unit_loss V.V (hf V hv).full (hf V hv).simple h)
  have hk : {V} ⊂ H := ssubset_of_subset_of_ne (Finset.singleton_subset_iff.mpr hv)
    (fun h => hne (Finset.mem_singleton.mp (h.symm ▸ hu)))
  have ht := (excess_of_minimal hx hr).2 {V} hk
  rw [score_singleton (le_whole (point x)), loss, Variation.domain_point] at ht
  have hp := (V.V.domain_isGreatest (whole B.X)).2 ⟨x, mem_univ _, rfl⟩
  omega

end
end ZilberPink.Coordinates.OrbitLoss
