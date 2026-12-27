import ZilberPink.MovingPeriods.MovingLinks
import ZilberPink.MovingPeriods.Comparison
import ZilberPink.Isolation.Arithmetic
import ZilberPink.Isolation.CoveredDrops
import ZilberPink.Isolation.RetainedLoss

/-!
# Conjugate rank change on sublists of simple factors

A single partner absorbing a factor's rank at the conjugate suffices
to remove that factor without decreasing the gain. If a maximal
factor survives, it must have a dependent partner at the original
point. The reduction uses a sublist minimal under inclusion among
those retaining the prescribed gain. This sublist can depend on
the conjugation, while the coefficient field is fixed in advance.

For the isolated arithmetic test, start with the list already
selected by `remainingFactors`. Impose the conjugate estimate
only on sublists with no controlled links and a dependent partner
for each factor of maximal rank. Keep the full list for the
projector estimate. The last theorem proves equivalence of the
universal criterion with the proper-map conjecture.
-/

/-! ## Selection of the sublist -/

namespace ZilberPink.Coordinates.OrbitLoss

open Classical Set WeightedVariation PairLoss PairGain ModelConjugation IrreducibleFactors
open private same_rank PairLoss.bounds PairLoss.restriction_le from ZilberPink.Isolation.PairLinks
noncomputable section
variable {B : ModelObj} {x y z : B.X} {Y : Subvariety B.X}
local notation "W" => WeightedVariation B.M 0
local notation "E" => whole B.X

/-- An external moving quotient, or a point quotient whose
joint and retained ranks are individually invariant. -/
def ControlledLink (U V : W) (x : B.X) : Prop :=
  U.MovingLink (A := B) (B := B) V x x ∨
    (DomainInvariant (B := B) (U.plus V).V ∧ DomainInvariant (B := B) V.V) ∧
      (U.plus V).V.pointOrbitRank x = V.V.pointOrbitRank x

/-- A filling comparison for the partner induces one for any
factor matched to it at maximal rank. This also gives a comparison
for the pair, whether or not the partner has maximal rank. -/
theorem ControlledLink.of_filling {U V : W}
    (ha : U.V.pointOrbitRank x = U.V.data.a E)
    (he : (U.plus V).V.pointOrbitRank x = V.V.pointOrbitRank x)
    (hv : FillingComparison (A := B) V) : ControlledLink (B := B) U V x := by
  have hm : U.OrbitMatch (A := B) (B := B) V x x := he
  have hu : FillingComparison (A := B) U := by
    obtain ⟨D, T, y, t, ht, hy, h⟩ := hv
    obtain ⟨a, hx⟩ := (h.plots hy ht).points x
    exact ⟨D, T, x, a, ht, ha, hm.trans hx⟩
  exact .inr ⟨⟨(hu.plus hv).invariant, hv.invariant⟩, he⟩

private theorem parameters_controlled (U V : W) :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (A : Action B σ) x, ControlledLink (B := B) U V x →
      (U.plus V).V.pointOrbitRank (A.e x) = V.V.pointOrbitRank (A.e x) := by
  by_cases h : DomainInvariant (B := B) (U.plus V).V ∧ DomainInvariant (B := B) V.V
  · obtain ⟨⟨S, hS⟩, ⟨T, hT⟩⟩ := h
    refine ⟨S ∪ T, fun σ hσ A x hx => ?_⟩
    have hj := hS σ (hσ.mono Finset.subset_union_left) A (point x)
    have hv := hT σ (hσ.mono Finset.subset_union_right) A (point x)
    rw [A.point, Variation.domain_point, Variation.domain_point] at hj hv
    rw [hj, hv]
    exact hx.elim (fun hm => hm.orbitMatch) And.right
  obtain ⟨S, hS⟩ := MovingLink.parameters (A := B) (B := B) U V
  exact ⟨S, fun σ hσ A x hx => (hS σ hσ A A x x (hx.resolve_right fun he => h he.1)).orbitMatch⟩

/-- No distinct ordered pair is a quotient on the input or a
controlled link at the point. A maximal factor must be dependent
on some distinct partner inside the sublist. -/
def UnresolvedLinks (K : Finset W) (Y : Subvariety B.X) (x : B.X) : Prop :=
  (∀ U ∈ K, ∀ V ∈ K, V ≠ U → V.V.data.a Y < (U.plus V).V.data.a Y ∧
    ¬ ControlledLink (B := B) U V x) ∧
  (∀ U ∈ K, U.V.pointOrbitRank x = U.V.data.a E →
    ∃ V ∈ K, V ≠ U ∧ (U.plus V).V.pointOrbitRank x < U.V.pointOrbitRank x + V.V.pointOrbitRank x)

private def changeAt (K : Finset W) (x y : B.X) :=
  (sum K.toList).V.pointOrbitRank y - (sum K.toList).V.pointOrbitRank x

private theorem essential {K : Finset W} {U : W} (hU : U ∈ K)
    (hf : NeatFactor (B := B) z U)
    (hd : changeAt (B := B) (K.erase U) x y < changeAt (B := B) K x y) :
    (∀ V ∈ K, V ≠ U → V.V.pointOrbitRank y < (U.plus V).V.pointOrbitRank y) ∧
    (U.V.pointOrbitRank x = U.V.data.a E →
      ∃ V ∈ K, V ≠ U ∧ (U.plus V).V.pointOrbitRank x < U.V.pointOrbitRank x + V.V.pointOrbitRank x) := by
  let T := (K.erase U).toList
  have he : (U :: T).toFinset = K.toList.toFinset := by
    rw [List.toFinset_cons, Finset.toList_toFinset, Finset.toList_toFinset, Finset.insert_erase hU]
  unfold changeAt at hd
  rw [← same_rank he x, ← same_rank he y] at hd
  change (sum T).V.pointOrbitRank y - (sum T).V.pointOrbitRank x <
    (U.plus (sum T)).V.pointOrbitRank y - (U.plus (sum T)).V.pointOrbitRank x at hd
  constructor
  · intro V hV hn
    have ht : V ∈ T := Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hn, hV⟩)
    have hk : (U.plus (sum T)).V.pointOrbitRank y - (sum T).V.pointOrbitRank y ≤
        (U.plus V).V.pointOrbitRank y - V.V.pointOrbitRank y := by
      rw [rank_restriction, rank_restriction]
      exact Filtered.rank_mono _ (PairLoss.restriction_le U T V ht)
    have := (PairLoss.bounds U (sum T) x).1
    omega
  intro hx
  have := (PairLoss.bounds U (sum T) y).2
  have := (U.V.domain_isGreatest E).2 ⟨y, mem_univ _, rfl⟩
  obtain ⟨V, hV, hl⟩ := simple_link U T hf.full hf.simple hx (by omega)
  obtain ⟨hn, hi⟩ := Finset.mem_erase.mp (Finset.mem_toList.mp hV)
  exact ⟨V, hi, hn, hl⟩

/-- The finite coefficients depend only on the original list.
For any conjugation and any sublist, a smaller list with at
least as much gain retains no transported quotient edges. -/
theorem parameters_unresolved_rank (H : Finset W) (hf : ∀ U ∈ H, NeatFactor (B := B) z U) :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (A : Action B σ) (Y : Subvariety B.X) x,
      A.e x ∈ (Y : Set B.X) → ∀ T ⊆ H, ∃ K ⊆ T, UnresolvedLinks (B := B) K Y x ∧
        (sum T.toList).V.pointOrbitRank (A.e x) - (sum T.toList).V.pointOrbitRank x ≤
          (sum K.toList).V.pointOrbitRank (A.e x) - (sum K.toList).V.pointOrbitRank x := by
  obtain ⟨S, hS⟩ := parameters_all (fun i : ↥H × ↥H =>
    parameters_controlled (B := B) i.1.val i.2.val)
  refine ⟨S, fun σ hσ A Y x hy T hT => ?_⟩
  let P := {K : Finset W | K ⊆ T ∧ changeAt (B := B) T x (A.e x) ≤ changeAt (B := B) K x (A.e x)}
  obtain ⟨K, ⟨hK, hg⟩, hm⟩ := wellFounded_lt.has_min P ⟨T, Finset.Subset.rfl, le_rfl⟩
  have hi := hK.trans hT
  have he (U : W) (hU : U ∈ K) := essential (B := B) (x := x) (y := A.e x) hU (hf U (hi hU))
    (lt_of_not_ge fun h => hm (K.erase U) ⟨(Finset.erase_subset _ _).trans hK, hg.trans h⟩ (Finset.erase_ssubset hU))
  refine ⟨K, hK, ⟨?_, fun U hU => (he U hU).2⟩, hg⟩
  intro U hU V hV hn
  have hlt := (he U hU).1 V hV hn
  constructor
  · have hb := (MovingField.right U V).increment B.smooth
      (show point (A.e x) ≤ Y from singleton_subset_iff.mpr hy)
    rw [Variation.domain_point, Variation.domain_point] at hb
    omega
  intro h
  have hp := hS σ hσ (⟨U, hi hU⟩, ⟨V, hi hV⟩) A x h
  exact hlt.ne' hp

end
end ZilberPink.Coordinates.OrbitLoss

/-! ## Remaining rank and degree estimates -/

namespace ZilberPink.Coordinates.OrbitLoss
open Set Classical RankSections IrreducibleFactors ModelConjugation WeightedVariation
open private invariant_sublists from ZilberPink.Isolation.Arithmetic
noncomputable section
variable {B : ModelObj} {z x : B.X}
local notation "W" => WeightedVariation B.M 0
local notation "E" => whole B.X

/-- A single coefficient field works for every unresolved sublist.
The point must satisfy the geometric tests at the source only. The
conjugate must lie on the input. Invariant sublists and those whose
potential gain falls short of the full excess require no estimate. -/
def UnresolvedGain (H : Finset W) (Y : Subvariety B.X) (T : Set B.X) : Prop :=
  ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (A : Action B σ) (x : B.X), x ∈ T → A.e x ∈ (Y : Set B.X) →
    ∀ K ⊆ remainingFactors (B := B) H Y x, UnresolvedLinks (B := B) K Y x →
      let V := (sum K.toList).V
      let b := (sum H.toList).V.data.e Y - (sum H.toList).V.pointOrbitRank x
      ¬ DomainInvariant (B := B) V → b ≤ V.data.a Y - V.pointOrbitRank x →
        V.pointOrbitRank (A.e x) - V.pointOrbitRank x < b

variable {H K : Finset (WeightedVariation B.M 0)} {Y : Subvariety B.X} {T : Set B.X}

/-- On points satisfying the period-codimension bounds, a surviving
maximal factor needs a partner with no filling comparison, with at
least as much point rank, and for which horizontal motion is not
forced. The partner can be of either maximal or smaller rank. -/
theorem UnresolvedLinks.partner (hr : UnresolvedLinks (B := B) K Y x)
    (hp : ∀ V ∈ K, V.V.PeriodCodimAt (B := B) x (V.V.data.p Y)) {U : W} (hU : U ∈ K)
    (hf : NeatFactor (B := B) z U) (ha : U.V.pointOrbitRank x = U.V.data.a E) :
    ∃ V ∈ K, V ≠ U ∧ V.V.data.a Y < (U.plus V).V.data.a Y ∧
      (U.plus V).V.pointOrbitRank x = V.V.pointOrbitRank x ∧
      U.V.data.a E ≤ V.V.pointOrbitRank x ∧ ¬ FillingComparison (A := B) V ∧
      U.V.data.p Y + V.V.data.p Y ≤ genericHorizontalRank (B := B) V.V := by
  obtain ⟨V, hV, hn, hl⟩ := hr.2 U hU ha
  obtain ⟨hi, hm⟩ := hr.1 U hU V hV hn
  have he : (U.plus V).V.pointOrbitRank x = V.V.pointOrbitRank x :=
    OrbitMatch.of_simple (A := B) (B := B) (x := x) (y := x) U V hf.full hf.simple ha hl
  have hj := (MovingField.left U V).orbit_le (point x)
  rw [Variation.domain_point, Variation.domain_point, he, ha] at hj
  exact ⟨V, hV, hn, hi, he, hj, fun hv => hm (ControlledLink.of_filling ha he hv), le_of_not_gt fun hh =>
    hm (.inl (MovingLink.of_horizontal (A := B) (B := B) U V hf.full hf.simple ha hl (hp U hU) (hp V hV) hh))⟩

theorem UnresolvedGain.remaining (hf : ∀ U ∈ H, NeatFactor (B := B) z U)
    (hs : T ⊆ (sum H.toList).V.maximalDropsIn Y) (hg : UnresolvedGain (B := B) H Y T) :
    RemainingGain (B := B) H Y T := by
  obtain ⟨P, hP⟩ := parameters_unresolved_rank H hf
  obtain ⟨R, hR⟩ := invariant_sublists (B := B) H
  obtain ⟨F, hF⟩ := hg
  refine ⟨P ∪ R ∪ F, ?_⟩
  intro σ hσ A x hx hy U b _ _
  let L := remainingFactors (B := B) H Y x
  have hL : L ⊆ H := Finset.filter_subset ..
  obtain ⟨K, hK, hK', hi⟩ := hP σ (fun c hc => hσ c (by simp [hc])) A Y x hy L hL
  let V := (sum K.toList).V
  have hb : 0 < b := by
    unfold b
    rw [← Variation.source_defect_point]
    exact sub_pos.mpr (hs hx).2.1
  refine hi.trans_lt ?_
  change V.pointOrbitRank (A.e x) - V.pointOrbitRank x < b
  by_cases hv : DomainInvariant (B := B) V
  · have he : V.pointOrbitRank (A.e x) = V.pointOrbitRank x :=
      hR σ (fun c hc => hσ c (by simp [hc])) A x K (hK.trans hL) hv
    rwa [he, sub_self]
  by_cases hl : b ≤ V.data.a Y - V.pointOrbitRank x
  · exact hF σ (hσ.mono Finset.subset_union_right) A x hx hy K hK hK' hv hl
  have := (V.domain_isGreatest Y).2 ⟨A.e x, hy, rfl⟩
  omega

theorem UnresolvedGain.of_finite (hs : T ⊆ (sum H.toList).V.maximalDropsIn Y)
    (hf : T.Finite) : UnresolvedGain (B := B) H Y T := by
  letI := hf.to_subtype
  obtain ⟨S, hS⟩ := parameters_all (fun x : ↥T => ModelConjugation.parameters_closed B (point x.val).isClosed)
  refine ⟨S, ?_⟩
  intro σ hσ A x hx _ K _ _ V b _ _
  have he : A.e x = x := (hS σ hσ ⟨x, hx⟩ A).le (mem_image_of_mem _ rfl)
  rw [he, sub_self]
  change 0 < (sum H.toList).V.data.e Y - (sum H.toList).V.pointOrbitRank x
  rw [← Variation.source_defect_point]
  exact sub_pos.mpr (hs hx).2.1

end
end ZilberPink.Coordinates.OrbitLoss

/-!
# Two residual arithmetic estimates

Discard a proper closed subset on the input before asking
either arithmetic question. Among the remaining points the
gain test concerns only those with an unresolved subcollection
for which the known lower bound on retained loss is insufficient.
-/

namespace ZilberPink.Coordinates.OrbitLoss
open Classical Set IrreducibleFactors WeightedVariation ModelConjugation SeparateFactors PairLoss
open private sufficient from ZilberPink.Isolation.Arithmetic
open private OpenIsolatedNondensity.dense_on_open from ZilberPink.Isolation.OpenInputs
noncomputable section
variable {B : ModelObj} (H : Finset (WeightedVariation B.M 0)) (Y : Subvariety B.X) (T : Set B.X)
local notation "V" => WeightedVariation.V (sum H.toList)

/-- The two types of excluded links require no arithmetic estimate. -/
def residualPoints : Set B.X :=
  {x ∈ testedPoints (B := B) H Y T | BoundsOn (B := B) H Y x ∧ ∀ U ∈ H, ∀ W ∈ H,
    x ∉ coveredDrops (B := B) U W Y ∪ horizontalQuotients (B := B) U W Y}

/-- The known losses are too small to guarantee that the point's
strict defect drop survives on conjugating the whole list. -/
def needsGain (x : B.X) : Prop :=
  ∃ K ⊆ remainingFactors (B := B) H Y x, UnresolvedLinks (B := B) K Y x ∧
    (V).data.e Y - (V).pointOrbitRank x ≤ score (point x) Y K ∧
    ∀ k, Retained B Y x K k → (V).data.e Y - (V).pointOrbitRank x ≤ score (point x) Y K - k

def ResidualEstimates : Prop :=
  let R := residualPoints (B := B) H Y T
  UnresolvedGain (B := B) H Y {x ∈ R | needsGain (B := B) H Y x} ∧
    UncoveredPairDegreeBound (B := B) H Y R

variable {H Y T} {z : B.X}

private theorem ResidualEstimates.gain (h : ResidualEstimates (B := B) H Y T)
    (hf : MovingSimple (B := B) z H) (ha : Additive (B := B) H)
    (hy : (V).data.a Y = (V).data.a (whole B.X)) :
    UnresolvedGain (B := B) H Y (residualPoints (B := B) H Y T) := by
  obtain ⟨P, hP⟩ := h.1
  obtain ⟨Q, hQ⟩ := parameters_retained hf ha
  refine ⟨P ∪ Q, ?_⟩
  intro σ hσ A x hx hx' K hk hl W b hi hg
  by_cases hr : needsGain (B := B) H Y x
  · exact hP σ (fun c hc => hσ c (by simp [hc])) A x ⟨hx, hr⟩ hx' K hk hl hi hg
  by_contra hn
  apply hr
  refine ⟨K, hk, hl, ?_, fun k hd => ?_⟩
  · simpa only [score, loss, Variation.domain_point] using hg
  have hh := hQ σ (fun c hc => hσ c (by simp [hc])) A Y x hy hx.2.1 K (hk.trans (Finset.filter_subset ..)) k hd
  unfold W b at hn
  simp only [score, loss, Variation.domain_point] at hh ⊢
  omega

private theorem residual_of_finite (hf : T.Finite) (hs : T ⊆ (V).maximalDropsIn Y) :
    ResidualEstimates (B := B) H Y T := by
  refine ⟨UnresolvedGain.of_finite (fun _ hx => hs hx.1.1.1) (hf.subset fun _ hx => hx.1.1.1), ?_⟩
  exact (pairDegreeBound_of_finite H.toList Y _ (hf.subset fun _ hx => hx.1.1)).uncovered

private theorem ResidualEstimates.nondense (h : ResidualEstimates (B := B) H Y T)
    (hf : ∀ U ∈ H, NeatFactor (B := B) z U) (ha : Additive (B := B) H)
    (hy : (V).data.a Y = (V).data.a (whole B.X))
    (hs : T ⊆ (V).maximalDropsIn Y) (hc : CoversOpenDrops (B := B) V Y T) :
    ¬ (Y : Set B.X) ⊆ closure T := by
  have hm : MovingSimple (B := B) z H := fun U hu => ⟨(hf U hu).simple, (hf U hu).full.orbitFromMonodromy⟩
  obtain ⟨P, hp, hn, hP⟩ := simultaneous hm ha hy
  let I := ↥H × ↥H
  obtain ⟨D, hd, hl, hD⟩ := proper_closed_quotients (B := B) Y (fun i : I => i.1.val)
    (fun i => i.2.val) (fun i => ⟨z, (hf _ i.1.property).full, (hf _ i.1.property).simple⟩)
  let O := P ∩ Dᶜ
  have ho : IsOpen O := hp.inter hd.isOpen_compl
  have hne : ((Y : Set B.X) ∩ O).Nonempty := Y.isIrreducible.2 _ _ hp hd.isOpen_compl hn (not_subset.mp hl.not_ge)
  let R := residualPoints (B := B) H Y T
  have hr : R ⊆ (V).maximalDropsIn Y := fun _ hx => hs hx.1.1
  have ht : testedPoints (B := B) H Y (T ∩ O) ⊆ R := by
    rintro x ⟨⟨hx, hxP, hxD⟩, hh⟩
    exact ⟨⟨hx, hh⟩, hP x ⟨(hs hx).1, hxP⟩, fun U hu W hw he => hxD (hD (⟨U, hu⟩, ⟨W, hw⟩) he)⟩
  obtain ⟨F, hF, hnF, he⟩ := hc
  have hc' : CoversOpenDrops (B := B) V Y (T ∩ O) :=
    ⟨F ∩ O, hF.inter ho, Y.isIrreducible.2 _ _ hF ho hnF hne,
      fun x hx hl => ⟨he x ⟨hx.1, hx.2.1⟩ hl, hx.2.2⟩⟩
  intro hh
  refine sufficient hf (inter_subset_left.trans hs) hc' ?_ ?_ (OpenIsolatedNondensity.dense_on_open ho hne hh)
  · obtain ⟨S, hS⟩ := (h.gain hm ha hy).remaining hf hr
    exact ⟨S, fun σ hσ A x hx => hS σ hσ A x (ht hx)⟩
  intro S
  have hY : R ⊆ Y := fun _ hx => (hr hx).1
  obtain ⟨Q, hQ, a, k, hk⟩ := (h.2.pairs hf hY).full hY S
  exact ⟨Q, hQ, a, k, fun x hx => hk x (ht hx)⟩

def IsolatedResidualEstimates : Prop := IsolatedFactorTest fun B H Y T =>
  CoversOpenDrops (B := B) (sum H.toList).V Y T → ResidualEstimates (B := B) H Y T

/-- Both assertions in the residual test remain open in general. -/
theorem conjecture_iff_residual_estimates : BKU.Conjecture ↔ IsolatedResidualEstimates := by
  constructor
  · intro h B d z H Y hd he hf ha hr hp
    obtain ⟨hi, hl⟩ := isolated_finiteness h B d z H Y hd he hf ha hr hp
    exact ⟨fun hc _ => residual_of_finite (hi hc) inter_subset_right,
      fun hc _ => residual_of_finite (hl hc) (fun _ hx => hx.1)⟩
  intro h
  apply conjecture_iff_open_isolated.mpr
  intro B d z H Y hd he hf ha hr hp
  obtain ⟨hi, hl⟩ := h B d z H Y hd he hf ha hr hp
  exact ⟨fun hc ho => (hi hc ho).nondense hf ha hr inter_subset_right ho,
    fun hc ho => (hl hc ho).nondense hf ha hr (fun _ hx => hx.1) ho⟩

end
end ZilberPink.Coordinates.OrbitLoss
