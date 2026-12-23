import ZilberPink.Isolation.Level

/-!
# Restrictions on the factors contributing to an isolated loss
-/

/-!
## Selecting a small list at a maximal singleton

The sublist is chosen relative to the dimension of the input,
which may be less than the dimension of the smooth base.
-/

namespace ZilberPink.Coordinates.OrbitLoss
open Set Classical WeightedVariation PairLoss IrreducibleFactors PairProjector
noncomputable section
variable {B : ModelObj} {d : ℕ} {z x : B.X} {Y : Subvariety B.X}
local notation "W" => WeightedVariation B.M 0
local notation "S" => whole B.X
local notation "f" => score (w := 0) (point x) S

/-- In the low-level problem every proper sublist loses at most
the dimension of the input. -/
def isolatedLow (H : Finset W) (Y : Subvariety B.X) : Set B.X :=
  {t ∈ (sum H.toList).V.maximalDropsIn Y |
    ∀ J ⊂ H, score (point t) Y J ≤ sdim Y}

/-- In the high-level problem every proper sublist retains its
full rank and the point is isolated even among strict drops. -/
def isolatedHigh (H : Finset W) (Y : Subvariety B.X) : Set B.X :=
  (firstDrops (B := B) H ∩ isolatedDrops (B := B) (sum H.toList).V Y) ∩
    (sum H.toList).V.maximalDropsIn Y

variable {H K : Finset (WeightedVariation B.M 0)}

theorem rank_eq_subset (ha : (sum H.toList).V.data.a Y = (sum H.toList).V.data.a S)
    (hk : K ⊆ H) : (sum K.toList).V.data.a Y = (sum K.toList).V.data.a S := by
  have h := score_mono (B := B) (w := 0) (le_whole Y) hk
  have hl := (sum K.toList).V.domain_mono (le_whole Y)
  simp only [score, loss] at h
  omega

private theorem maximal_subset_excess (hk : K ⊆ H) (hx : x ∈ (sum H.toList).V.maximalDropsIn Y)
    (hl : sdim Y < score (point x) Y K) : x ∈ (sum K.toList).V.maximalDropsIn Y := by
  refine ⟨hx.1, ?_, fun Z hz hp he => hx.2.2 Z hz hp ?_⟩
  · rw [score, loss, Variation.domain_point] at hl
    rw [Variation.source_defect_point, Variation.source_defect_sdim]
    omega
  have ht := score_mono (B := B) (w := 0) hz hk
  simp only [score, loss] at ht
  simp only [Variation.source_defect_sdim] at he ⊢
  omega

theorem select_isolated_low (hx : x ∈ (sum H.toList).V.maximalDropsIn Y) :
    ∃ K ⊆ H, x ∈ isolatedLow (B := B) K Y := by
  let T := H.powerset.filter (fun K => sdim Y < score (point x) Y K)
  have ht : H ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun _ h => h), ?_⟩
    have he := hx.2.1
    rw [Variation.source_defect_point, Variation.source_defect_sdim] at he
    rw [score, loss, Variation.domain_point]
    omega
  obtain ⟨K, hK, hm⟩ := T.exists_min_image Finset.card ⟨H, ht⟩
  obtain ⟨hk, hh⟩ := Finset.mem_filter.mp hK
  have hs := Finset.mem_powerset.mp hk
  refine ⟨K, hs, maximal_subset_excess hs hx hh, fun J hJ => le_of_not_gt fun he => ?_⟩
  exact (Finset.card_lt_card hJ).not_ge (hm J (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hJ.1.trans hs), he⟩))

theorem isolated_low_size (hf : ∀ U ∈ H, NeatFactor (B := B) z U)
    (ha : (sum H.toList).V.data.a Y = (sum H.toList).V.data.a S) (he : sdim Y = d)
    (hx : x ∈ isolatedLow (B := B) H Y) :
    sizeTest (B := B) z d H ∧ (d : ℤ) < (sum H.toList).V.data.a S ∧
      (H.card = 2 * (d + 1) → UnitMatching f H ∧ f H = (d : ℤ) + 1 ∧
        ∀ T ⊆ H, 2 * f T = (matched f T).card) := by
  have hd := (isolated_full_period hx.1).1
  have hp := hx.1.2.1
  rw [Variation.source_defect_point, Variation.source_defect_sdim, ha, he] at hp
  have hr : 0 ≤ (sum H.toList).V.pointOrbitRank x := Filtered.rank_nonneg _ _
  have hh : (↑(d + 1) : ℤ) ≤ f H := by
    rw [score, loss, Variation.domain_point]
    omega
  have hm (K : Finset W) (hk : K ⊂ H) : f K < (↑(d + 1) : ℤ) := by
    have hl := hx.2 K hk
    rw [he, score, loss, rank_eq_subset ha hk.1] at hl
    unfold score loss
    omega
  have h₀ : 0 ≤ f ∅ := sub_nonneg.mpr ((sum _).V.domain_mono (le_whole (point x)))
  have ht := le_whole (point x)
  refine ⟨?_, by omega, ?_⟩
  · apply minimal_size (score_mono ht) (score_subadditive ht) h₀ hh hm
    intro i hi hj j _ T _ ht' hg
    have hs := simple_jump i j T (hf i hi).full hj.1 ht' hg
    have := hj.2
    omega
  intro hc
  exact maximal_matching (n := d + 1) (score_mono ht) (score_subadditive ht) (by omega) h₀ hc hh hm

end
end ZilberPink.Coordinates.OrbitLoss

/-!
## Cardinality bounds when some slots lose at least two dimensions

Under generic additivity, loss on a sublist is at least the
sum of the individual losses. Two further slots suffice to
increase an integer loss that has not yet reached its maximum.
-/

namespace ZilberPink.Coordinates.OrbitLoss
open Set Classical WeightedVariation PairLoss IrreducibleFactors PairProjector
noncomputable section
variable {B : ModelObj} {d : ℕ} {z x : B.X} {Y : Subvariety B.X}
local notation "W" => WeightedVariation B.M 0
local notation "S" => whole B.X
local notation "f" => score (w := 0) (point x) S

open private extend_score from ZilberPink.PointBounds.Loss
variable {H K : Finset (WeightedVariation B.M 0)}

private theorem loss_of_large_drops (ha : Additive (B := B) H) (hK : K ⊆ H)
    (hx : ∀ U ∈ K, 2 ≤ f {U}) : 2 * (K.card : ℤ) ≤ f K := by
  have hm (L : List W) (hs : L.toFinset ⊆ K) (hn : L.Nodup) :
      2 * (L.length : ℤ) ≤ loss (sum L) (point x) S := by
    induction L with
    | nil => exact sub_nonneg.mpr ((sum []).V.domain_mono (le_whole _))
    | cons U L ih =>
      have he := ha (U :: L) (hs.trans hK) hn
      rw [List.toFinset_cons] at hs
      have hk := (Finset.subset_insert U L.toFinset).trans hs
      have hj := ih hk hn.of_cons
      have hu := hx U (hs (Finset.mem_insert_self ..))
      rw [score_singleton (le_whole _)] at hu
      rw [List.map_cons, List.sum_cons, ← ha L (hk.trans hK) hn.of_cons] at he
      have ht : (sum (U :: L)).V.data.a (point x) ≤ U.V.data.a (point x) + (sum L).V.data.a (point x) :=
        U.V.directSum_domain_le (sum L).V (U.weight.trans (sum L).weight.symm) _
      simp only [loss, List.length_cons] at hj hu ⊢
      omega
  have hk := hm K.toList (by simp) K.nodup_toList
  rwa [Finset.length_toList] at hk

/-- If all n slots lose at least two, then 2n ≤ d+2. If only
b < n of them do so, then n+3b ≤ 2d+2. -/
theorem isolated_low_count (ha : Additive (B := B) H)
    (he : (sum H.toList).V.data.a Y = (sum H.toList).V.data.a S)
    (hx : x ∈ isolatedLow (B := B) H Y) (hk : K ⊆ H) (hl : ∀ U ∈ K, 2 ≤ f {U}) :
    (K = H ∧ 2 * (H.card : ℤ) ≤ sdim Y + 2) ∨
      (K ⊂ H ∧ H.card + 3 * (K.card : ℤ) ≤ 2 * sdim Y + 2) := by
  have hd := (isolated_full_period hx.1).1
  have hh : sdim Y < f H := by
    have hu := hx.1.2.1
    rw [Variation.source_defect_point, Variation.source_defect_sdim, he] at hu
    rw [score, loss, Variation.domain_point]
    omega
  have hm (T : Finset W) (hT : T ⊂ H) : f T ≤ sdim Y := by
    have ht := hx.2 T hT
    rwa [score, loss, rank_eq_subset he hT.1] at ht
  by_cases eq : K = H
  · subst K
    refine .inl ⟨rfl, ?_⟩
    by_cases h : H.Nonempty
    · obtain ⟨U, hU⟩ := h
      have hu := Finset.erase_ssubset hU
      have h₁ := loss_of_large_drops ha hu.1 (fun V hv => hl V (hu.1 hv))
      have h₂ := hm (H.erase U) hu
      have hc := Finset.card_erase_add_one hU
      omega
    have := Finset.not_nonempty_iff_eq_empty.mp h
    rw [this, Finset.card_empty]
    omega
  have hs := ssubset_of_subset_of_ne hk eq
  have h₁ := loss_of_large_drops ha hk hl
  have h₂ := hm K hs
  let n := (sdim Y + 1 - f K).toNat
  have hn : f K + (n : ℤ) = sdim Y + 1 := by unfold n; omega
  have ht := le_whole (point x)
  obtain ⟨T, hT, hc, hp⟩ := extend_score (score_mono ht) (score_subadditive ht) hk n (by omega)
  have eq : T = H := by
    by_contra ne
    have := hm T (ssubset_of_subset_of_ne hT ne)
    omega
  subst T
  exact .inr ⟨hs, by omega⟩

end
end ZilberPink.Coordinates.OrbitLoss

/-!
## Level two at an isolated excessive drop

An unchanged slot above level one that contributes to a
minimal loss forces a two-slot witness. Otherwise every
such slot loses at least two dimensions on its own.
-/

namespace ZilberPink.Coordinates.OrbitLoss
open Set Classical WeightedVariation PairLoss IrreducibleFactors PairProjector
noncomputable section
variable {B : ModelObj} {d : ℕ} {z x : B.X} {Y : Subvariety B.X}
local notation "W" => WeightedVariation B.M 0
local notation "S" => whole B.X
local notation "f" => score (w := 0) (point x) S

variable {H : Finset (WeightedVariation B.M 0)} {U V : WeightedVariation B.M 0}

private theorem excess_of_minimal (hx : x ∈ isolatedLow (B := B) H Y)
    (hr : (sum H.toList).V.data.a Y = (sum H.toList).V.data.a S) :
    sdim Y < f H ∧ ∀ K ⊂ H, f K ≤ sdim Y := by
  refine ⟨?_, fun K hk => ?_⟩
  · have hh := hx.1.2.1
    rw [Variation.source_defect_point, Variation.source_defect_sdim, hr] at hh
    rw [score, loss, Variation.domain_point]
    omega
  have ht := hx.2 K hk
  rwa [score, loss, rank_eq_subset hr hk.1] at ht

private theorem contributing_pair (hu : U ∈ H) (h₁ : f {U} = 0)
    (hd : f (H.erase U) < f H) : ∃ V ∈ H, U ≠ V ∧ f {V} < f {U, V} := by
  by_contra! hp
  have small (K : Finset W) (hk : K ⊆ H.erase U) : f (insert U K) ≤ f K := by
    induction K using Finset.induction_on with
    | empty => exact h₁.le.trans (sub_nonneg.mpr ((sum _).V.domain_mono (le_whole _)))
    | @insert V T _ ih =>
      have he := ih ((Finset.subset_insert V T).trans hk)
      have ht := Finset.mem_erase.mp (hk (Finset.mem_insert_self ..))
      have hh := hp V ht.2 (Ne.symm ht.1)
      have hs := score_subadditive (le_whole (point x)) U {V} T
      rw [Finset.singleton_union] at hs
      omega
  have h := small (H.erase U) (fun _ h => h)
  rw [Finset.insert_erase hu] at h
  exact hd.not_ge h

private theorem no_excess_pair (hx : x ∈ isolatedLow (B := B) H Y)
    (hs : {U, V} ⊂ H) {Z : Subvariety B.X} (hz : Z ≤ Y) (hp : x ∈ (Z : Set B.X)) :
    (U.plus V).V.data.e Y ≤ (U.plus V).V.data.e Z := by
  by_contra! he
  have hh : (sum H.toList).V.data.e Z < (sum H.toList).V.data.e Y := by
    have ht := score_mono (B := B) (w := 0) hz hs.1
    rw [score_pair hz, score, loss, loss] at ht
    simp only [Variation.source_defect_sdim] at he ⊢
    omega
  rw [hx.1.2.2 Z hz hp hh] at he
  have hd := hx.2 _ hs
  rw [score_pair (show point x ≤ Y from singleton_subset_iff.mpr hx.1.1), loss] at hd
  simp only [Variation.source_defect_sdim, B.point_dim] at he
  omega

/-- Slots above adjoint level one. In the low case these have
level exactly two. -/
def aboveOne (H : Finset W) := H.filter (fun T => ¬ LevelAtMostOne (B := B) T.V)

def secondLevelSize (d : ℕ) (H : Finset W) : Prop :=
  let K := aboveOne (B := B) H
  (K = H ∧ (H.card = 2 ∨ 2 * H.card ≤ d + 2)) ∨ (K ⊂ H ∧ H.card + 3 * K.card ≤ 2 * d + 2)

theorem pair_or_individual (P : SmoothPiece B Y) (t : P.B.X)
    (hf : ∀ U ∈ H, NeatFactor (B := B) z U)
    (hr : (sum H.toList).V.data.a Y = (sum H.toList).V.data.a S)
    (hx : P.val t ∈ isolatedLow (B := B) H Y) :
    (aboveOne (B := B) H = H ∧ H.card = 2) ∨
      ∀ U ∈ aboveOne (B := B) H, 2 ≤ score (point (P.val t)) S {U} := by
  by_cases hp : ∀ U ∈ aboveOne (B := B) H, 2 ≤ score (point (P.val t)) S {U}
  · exact Or.inr hp
  left
  push Not at hp
  obtain ⟨U, hu, hsmall⟩ := hp
  obtain ⟨hu, hU⟩ := Finset.mem_filter.mp hu
  have ht := le_whole (point (P.val t))
  have hfull := (hf U hu).full
  have hsimple := (hf U hu).simple
  have ho : U.V.pointOrbitRank (P.val t) = U.V.data.a S := by
    rw [score_singleton ht, loss, Variation.domain_point] at hsmall
    have h₁ : U.V.data.a S - U.V.pointOrbitRank (P.val t) ≠ 1 :=
      fun h => hU (level_of_unit_loss U.V hfull hsimple h)
    have := (U.V.domain_isGreatest S).2 ⟨P.val t, mem_univ _, rfl⟩
    omega
  have h₀ : score (point (P.val t)) S {U} = 0 := by
    rw [score_singleton ht, loss, Variation.domain_point, ho, sub_self]
  obtain ⟨hl, hm⟩ := excess_of_minimal hx hr
  obtain ⟨V, hv, hne, hs⟩ := contributing_pair hu h₀ ((hm _ (Finset.erase_ssubset hu)).trans_lt hl)
  have hV : ¬ LevelAtMostOne (B := B) V.V :=
    fun he => hs.ne' (mixed_pair_of_level U V hfull hsimple hU he ho)
  have hk : {U, V} ⊆ H := Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)
  have he : {U, V} = H := by
    by_contra hg
    have ha : (U.plus V).V.data.a Y = (U.plus V).V.data.a S := by
      have hj := score_mono (B := B) (w := 0) (le_whole Y) hk
      rw [score_pair (le_whole Y), score, loss, loss, hr] at hj
      exact le_antisymm ((U.plus V).V.domain_mono (le_whole _)) (by omega)
    rw [score_pair ht, score_singleton ht] at hs
    have hn := pair_loss_on_piece U V P t ⟨hfull, hsimple, hU⟩ ha ho
      (fun _ hz hh => no_excess_pair hx (ssubset_of_subset_of_ne hk hg) hz hh)
    exact hs.ne' hn
  subst H
  exact ⟨Finset.filter_eq_self.mpr (by simp [hU, hV]), Finset.card_pair hne⟩

theorem secondLevelSize_of_piece (P : SmoothPiece B Y) (t : P.B.X)
    (hf : ∀ U ∈ H, NeatFactor (B := B) z U) (ha : Additive (B := B) H)
    (hr : (sum H.toList).V.data.a Y = (sum H.toList).V.data.a S) (he : sdim Y = d)
    (hx : P.val t ∈ isolatedLow (B := B) H Y) : secondLevelSize (B := B) d H := by
  rcases pair_or_individual P t hf hr hx with hh | hh
  · exact .inl ⟨hh.1, .inl hh.2⟩
  rcases isolated_low_count ha hr hx (K := aboveOne (B := B) H) (Finset.filter_subset _ _) hh with hg | hg
  · exact .inl ⟨hg.1, .inr (by have := hg.2; omega)⟩
  exact .inr ⟨hg.1, by have := hg.2; omega⟩

end
end ZilberPink.Coordinates.OrbitLoss
