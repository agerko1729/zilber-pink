import ZilberPink.MovingPeriods.FiniteMatches
import ZilberPink.MovingPeriods.HorizontalMatches
import ZilberPink.Isolation.Theorem
import ZilberPink.MTListSingle

/-!
# Pairwise rank losses excluded on a dense open set

The orbit of the second summand must have strictly smaller dimension
than the generic joint orbit on the input. Neither additivity nor
maximal period dimension on the input is needed.
-/

namespace ZilberPink.Coordinates.OrbitLoss
open Set Classical WeightedVariation IrreducibleFactors
noncomputable section
variable {B : ModelObj} {z : B.X} {Y : Subvariety B.X}
local notation "W" => WeightedVariation B.M 0
local notation "E" => whole B.X

/-- On an input with neat factors, this locus misses a relative open
subset. The last test combines two strict inequalities. -/
def exceptionalMatches (H : Finset W) (Y : Subvariety B.X) : Set B.X :=
  {x | ∃ U ∈ H, ∃ V ∈ H, U.V.pointOrbitRank x = U.V.data.a E ∧
    V.V.pointOrbitRank x = V.V.data.a E ∧ V.V.data.a E < (U.plus V).V.data.a Y ∧
    (U.plus V).V.pointOrbitRank x < U.V.pointOrbitRank x + V.V.pointOrbitRank x ∧
    min (pointHorizontalRank (B := B) U.V x) (pointHorizontalRank (B := B) V.V x) <
      min (U.V.data.p Y + V.V.data.p Y) (U.V.pointOrbitRank x)}

private theorem relative_all {I : Type} [Finite I] {P : I → B.X → Prop}
    (h : ∀ i, ∃ O : Set B.X, IsOpen O ∧ ((Y : Set B.X) ∩ O).Nonempty ∧
      ∀ x ∈ (Y : Set B.X) ∩ O, P i x) :
    ∃ O : Set B.X, IsOpen O ∧ ((Y : Set B.X) ∩ O).Nonempty ∧
      ∀ x ∈ (Y : Set B.X) ∩ O, ∀ i, P i x := by
  choose O ho hn hP using h
  refine ⟨⋂ i, O i, isOpen_iInter_of_finite ho, ?_, fun x hx i => hP i x ⟨hx.1, mem_iInter.mp hx.2 i⟩⟩
  by_contra hh
  have hd : ∀ x ∈ (Y : Set B.X), ∃ i, x ∈ (O i)ᶜ := by
    intro x hx
    by_contra! ha
    exact hh ⟨x, hx, mem_iInter.mpr (fun i => not_not.mp (ha i))⟩
  obtain ⟨i, hi⟩ := Cover.one_member Y.isIrreducible _ (fun i => (ho i).isClosed_compl) hd
  obtain ⟨x, hx, he⟩ := hn i
  exact hi hx he

theorem open_avoids_matches (H : Finset W) (Y : Subvariety B.X)
    (h : ∀ U ∈ H, NeatFactor (B := B) z U) :
    ∃ O : Set B.X, IsOpen O ∧ ((Y : Set B.X) ∩ O).Nonempty ∧
      ∀ x ∈ (Y : Set B.X) ∩ O, x ∉ exceptionalMatches (B := B) H Y ∧
        ∀ U ∈ H, U.V.PeriodCodimAt (B := B) x (U.V.data.p Y) := by
  obtain ⟨Ω, ho, hn, hp⟩ := relative_all (fun U : ↥H =>
    U.val.V.exists_relative_open_periodCodimAt (B := B) Y)
  let I := {t : ↥H × ↥H // t.2.val.V.data.a E < (t.1.val.plus t.2.val).V.data.a Y}
  choose F hF ha hm using (fun i : I =>
    i.val.1.val.simple_match_cover (B := B) i.val.2.val
      (h _ i.val.1.property).full (h _ i.val.1.property).simple
      (h _ i.val.2.property).full (h _ i.val.2.property).simple)
  letI (i : I) : Finite (F i) := (hF i).to_subtype
  have avoids (i : Σ j : I, ↥(F j)) : ∃ O : Set B.X, IsOpen O ∧
      ((Y : Set B.X) ∩ O).Nonempty ∧ ∀ x ∈ (Y : Set B.X) ∩ O, x ∉ (i.2.val : Set B.X) := by
    refine ⟨_, i.2.val.isClosed.isOpen_compl, not_subset.mp ?_, fun _ hx => hx.2⟩
    intro hi
    exact i.1.property.not_ge
      (((i.1.val.1.val.plus i.1.val.2.val).V.domain_mono hi).trans_eq (ha _ _ i.2.property))
  obtain ⟨D, hd, he, hw⟩ := relative_all avoids
  refine ⟨Ω ∩ D, ho.inter hd, Y.isIrreducible.2 _ _ ho hd hn he, ?_⟩
  rintro x ⟨hx, hxΩ, hxD⟩
  have hp' := hp x ⟨hx, hxΩ⟩
  refine ⟨?_, fun U hu => hp' ⟨U, hu⟩⟩
  rintro ⟨U, hu, V, hv, hub, hvb, hr, hl, hk⟩
  let i : I := ⟨(⟨U, hu⟩, ⟨V, hv⟩), hr⟩
  obtain ⟨T, ht, hxT⟩ := hm i x hub hvb hl (hp' i.val.1) (hp' i.val.2)
    (lt_of_lt_of_le hk (min_le_left _ _)) (lt_of_lt_of_le hk (min_le_right _ _))
  exact hw x ⟨hx, hxD⟩ ⟨i, T, ht⟩ hxT

end
end ZilberPink.Coordinates.OrbitLoss

/-!
## Horizontal restrictions on the isolated-point test
-/

namespace ZilberPink.Coordinates.OrbitLoss
open Classical Set IrreducibleFactors WeightedVariation PairLoss
open private generic_eq horizontal_at_max from ZilberPink.MovingPeriods.Horizontal
noncomputable section
variable {B : ModelObj} {r : ℕ} {z x : B.X}
local notation "W" => WeightedVariation B.M 0
local notation "E" => whole B.X

/-- Dimension of the generic horizontal space modulo the parabolic. -/
def genericHorizontalRank (V : Variation B.M r) : ℤ :=
  pointHorizontalRank (B := B) V (V.domain_isGreatest E).1.choose

theorem horizontal_eq_generic (V : Variation B.M r)
    (h : V.pointOrbitRank x = V.data.a E) :
    pointHorizontalRank (B := B) V x = genericHorizontalRank (B := B) V := by
  have he := (V.domain_isGreatest E).1.choose_spec.2
  exact le_antisymm (horizontal_at_max V _ _ he h) (horizontal_at_max V _ _ h he)

theorem horizontal_lt_of_higher (V : Variation B.M r) (hn : ¬ LevelAtMostOne (B := B) V) :
    genericHorizontalRank (B := B) V < V.data.a E := by
  obtain ⟨x, _, hx⟩ := (V.domain_isGreatest E).1
  rw [← horizontal_eq_generic V hx, ← hx]
  by_contra! hh
  apply hn
  apply (level_one_iff_horizontal V x).mpr
  rw [generic_eq V x hx]
  let H := horizontalSpace V.label (V.H x x)
  let P := parabolicSpace V.label (V.H x x)
  let L := V.pointLieSpace x
  have hp : P ≤ H := parabolic_le_horizontal _ (V.polarized _ _ (V.covers x)).basis
  change Filtered.rank P L ≤ Filtered.rank P (L ⊓ H) at hh
  unfold Filtered.rank at hh
  rw [inf_assoc, inf_eq_right.mpr hp] at hh
  have he : L ⊓ H = L := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  exact inf_eq_left.mp he

/-- Removing the exceptional matches does not change the universal
non-density question for isolated high- or low-level samples. -/
theorem conjecture_iff_outside_matches : BKU.Conjecture ↔
    IsolatedFactorTest (fun B H Y T =>
      ¬ (Y : Set B.X) ⊆ closure (T \ exceptionalMatches (B := B) H Y)) := by
  rw [conjecture_iff_isolated_nondensity]
  constructor
  · intro h B d z H Y hd he hf ha hr hp
    obtain ⟨hi, hl⟩ := h B d z H Y hd he hf ha hr hp
    exact ⟨fun hH hs => hi hH (hs.trans (closure_mono diff_subset)),
      fun hH hs => hl hH (hs.trans (closure_mono diff_subset))⟩
  intro h B d z H Y hd he hf ha hr hp
  obtain ⟨hi, hl⟩ := h B d z H Y hd he hf ha hr hp
  obtain ⟨O, ho, hn, hO⟩ := open_avoids_matches H Y hf
  have aux (T : Set B.X) (hs : T ⊆ Y)
      (ht : ¬ (Y : Set B.X) ⊆ closure (T \ exceptionalMatches (B := B) H Y)) :
      ¬ (Y : Set B.X) ⊆ closure T := by
    let C := closure (T \ exceptionalMatches (B := B) H Y)
    obtain ⟨x, hx, hxO, hxC⟩ := Y.isIrreducible.2 O Cᶜ ho isClosed_closure.isOpen_compl hn (not_subset.mp ht)
    intro hY
    obtain ⟨y, ⟨hy, hyc⟩, hyt⟩ :=
      mem_closure_iff.mp (hY hx) (O ∩ Cᶜ) (ho.inter isClosed_closure.isOpen_compl) ⟨hxO, hxC⟩
    exact hyc (subset_closure ⟨hyt, (hO y ⟨hs hyt, hy⟩).1⟩)
  exact ⟨fun hh => aux _ (fun _ hx => hx.2.1) (hi hh), fun hh => aux _ (fun _ hx => hx.1.1) (hl hh)⟩

end
end ZilberPink.Coordinates.OrbitLoss

namespace ZilberPink.Coordinates.OrbitLoss
open Classical Set IrreducibleFactors WeightedVariation PairLoss
noncomputable section
variable {B : ModelObj} {x : B.X} {Y : Subvariety B.X}
local notation "W" => WeightedVariation B.M 0
local notation "E" => whole B.X

/-- A two-factor isolated high-level test outside the excluded
locus must have small total individual period dimension. -/
theorem period_bound_of_high_pair {H : Finset W} (hc : HighCase (B := B) H)
    (ha : Additive (B := B) H) (hr : (sum H.toList).V.data.a Y = (sum H.toList).V.data.a E)
    (hx : x ∈ firstDrops (B := B) H) (hn : x ∉ exceptionalMatches (B := B) H Y)
    {U V : W} (hu : U ∈ H) (hv : V ∈ H) (hne : U ≠ V) :
    U.V.data.p Y + V.V.data.p Y ≤ min (genericHorizontalRank (B := B) U.V) (genericHorizontalRank (B := B) V.V) := by
  have hs : {U, V} ⊆ H := Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)
  have he : {U, V} = H := Finset.eq_of_subset_of_card_le hs (by rw [Finset.card_pair hne]; exact hc.2.1)
  have hmax (T : W) (ht : T ∈ H) : T.V.pointOrbitRank x = T.V.data.a E := by
    have hsub : {T} ⊂ H := by
      refine ssubset_of_subset_of_ne (Finset.singleton_subset_iff.mpr ht) fun h' => ?_
      have hi := congrArg Finset.card (h'.trans he.symm)
      rw [Finset.card_singleton, Finset.card_pair hne] at hi
      omega
    have hl := hx.2 {T} hsub
    rw [score_singleton (le_whole _), loss, Variation.domain_point] at hl
    omega
  have hU := hmax U hu
  have hV := hmax V hv
  have hj : (U.plus V).V.data.a E = U.V.data.a E + V.V.data.a E := by
    have hh := ha [U, V] (by simpa using hs) (by simp [hne])
    change (U.plus (sum [V])).V.data.a E = _ at hh
    rw [WeightedVariation.sum_singleton] at hh
    simpa using hh
  have hy : (U.plus V).V.data.a Y = (U.plus V).V.data.a E := by
    have hi := score_pair (le_whole Y) U V
    rw [he, score, loss, hr, sub_self, loss] at hi
    omega
  have hd : 0 < score (point x) E {U, V} := he.symm ▸ hx.1
  rw [score_pair (le_whole _), loss, Variation.domain_point] at hd
  have hl := (MovingField.right U V).orbit_le (point x)
  simp only [Variation.domain_point] at hl
  have hlev : ¬ LevelAtMostOne (B := B) U.V := by
    intro h
    apply hc.2.2.2 U hu
    exact fun t A hA i j ht => h t A hA i j (by omega)
  have hu' := horizontal_lt_of_higher U.V hlev
  by_contra! ho
  apply hn
  refine ⟨U, hu, V, hv, hU, hV, by omega, by omega, ?_⟩
  rw [horizontal_eq_generic U.V hU, horizontal_eq_generic V.V hV, hU]
  exact lt_min ho ((min_le_left _ _).trans_lt hu')

end
end ZilberPink.Coordinates.OrbitLoss
