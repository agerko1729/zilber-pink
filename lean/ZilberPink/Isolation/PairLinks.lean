import ZilberPink.PointBounds.Pairs
import ZilberPink.MTListSingle
import ZilberPink.MovingPeriods.HorizontalMatches
import ZilberPink.OrbitLoss.Factors

/-!
# Pairwise dependence of simple factors at a point

A factor with full and rationally simple monodromy contributes its
entire orbit dimension if it does so over each other factor separately.
Thus for a list of such factors of maximal rank at a point, preserving
the pairwise dependencies is enough to prevent the joint rank increasing.
-/

namespace ZilberPink.Coordinates.PairLoss

open PairGain WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} {z x y : B.X}
local notation "W" => WeightedVariation B.M w

private theorem empty_rank (x : B.X) : (empty B.M w).V.pointOrbitRank x = 0 := by
  apply Filtered.rank_eq_zero_of_le
  intro T _
  rw [Subsingleton.elim (α := Mat 0) T 0]
  exact Submodule.zero_mem _

private theorem bounds (U V : W) (x : B.X) :
    0 ≤ (U.plus V).V.pointOrbitRank x - V.V.pointOrbitRank x ∧
    (U.plus V).V.pointOrbitRank x - V.V.pointOrbitRank x ≤ U.V.pointOrbitRank x := by
  rw [rank_axisLeft]
  exact ⟨Filtered.rank_nonneg _ _,
    Filtered.rank_mono _ (fun A hA => project_first U V x ((mem_left U V x A).mp hA))⟩

private theorem restriction_le (U : W) (L : List W) (V : W) (hV : V ∈ L) :
    restriction U (sum L) x ≤ restriction U V x := by
  induction L with
  | nil => simp at hV
  | cons T L ih =>
    change restriction U (T.plus (sum L)) x ≤ _
    rw [restriction_plus]
    rcases List.mem_cons.mp hV with rfl | h
    · exact inf_le_left
    exact inf_le_right.trans (ih h)

/-- A rank loss for a simple factor of maximal individual rank
over a list always has a witness in the list. -/
theorem simple_link (U : W) (L : List W) (hf : U.V.FullMonodromyLie B.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))
    (hx : U.V.pointOrbitRank x = U.V.data.a (whole B.X))
    (hl : (U.plus (sum L)).V.pointOrbitRank x < U.V.pointOrbitRank x + (sum L).V.pointOrbitRank x) :
    ∃ V ∈ L, (U.plus V).V.pointOrbitRank x < U.V.pointOrbitRank x + V.V.pointOrbitRank x := by
  induction L with
  | nil =>
    change (U.plus (empty B.M w)).V.pointOrbitRank x < _ + (empty B.M w).V.pointOrbitRank x at hl
    rw [plus_empty, empty_rank, add_zero] at hl
    exact (lt_irrefl _ hl).elim
  | cons V L ih =>
    rcases simple_axisLeft U V hf hs hx with he | he
    · refine ⟨V, .head _, ?_⟩
      have h := rank_axisLeft U V x
      rw [he, Filtered.rank, bot_inf_eq, sub_self] at h
      have := (bounds U (sum (V :: L)) x).1
      omega
    have hk : restriction U (sum L) x ≤ restriction U V x := by
      intro A hA
      refine ⟨hA.1, ?_⟩
      rw [he]
      exact project_first U (sum L) x ((mem_left U (sum L) x A).mp hA.2)
    have heq : (U.plus (sum (V :: L))).V.pointOrbitRank x - (sum (V :: L)).V.pointOrbitRank x =
        (U.plus (sum L)).V.pointOrbitRank x - (sum L).V.pointOrbitRank x := by
      rw [rank_restriction, rank_restriction]
      change Filtered.rank _ (restriction U (V.plus (sum L)) x) = _
      rw [restriction_plus, inf_eq_right.mpr hk]
    obtain ⟨T, ht, hd⟩ := ih (by omega)
    exact ⟨T, .tail _ ht, hd⟩

/-- The final list may contain factors of smaller than generic rank.
Its rank change bounds the rank change of the whole list. -/
theorem rank_change_le_of_simple_links (L T : List W)
    (hf : ∀ U ∈ L, U.V.FullMonodromyLie B.smooth z ∧
      NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)) ∧
      U.V.pointOrbitRank x = U.V.data.a (whole B.X))
    (hl : ∀ U ∈ L, ∀ V ∈ L ++ T,
      (U.plus V).V.pointOrbitRank x < U.V.pointOrbitRank x + V.V.pointOrbitRank x →
      (U.plus V).V.pointOrbitRank y = V.V.pointOrbitRank y) :
    (sum (L ++ T)).V.pointOrbitRank y - (sum (L ++ T)).V.pointOrbitRank x ≤
      (sum T).V.pointOrbitRank y - (sum T).V.pointOrbitRank x := by
  induction L with
  | nil => exact le_rfl
  | cons U L ih =>
    obtain ⟨hU, hs, hu⟩ := hf U (.head _)
    have hi := ih (fun V hv => hf V (.tail _ hv))
      (fun V hv W' ht => hl V (.tail _ hv) W' (.tail _ ht))
    change (U.plus (sum (L ++ T))).V.pointOrbitRank y - (U.plus (sum (L ++ T))).V.pointOrbitRank x ≤ _
    by_cases hd : (U.plus (sum (L ++ T))).V.pointOrbitRank x <
        U.V.pointOrbitRank x + (sum (L ++ T)).V.pointOrbitRank x
    · obtain ⟨V, hv, hp⟩ := simple_link U (L ++ T) hU hs hu hd
      have he := hl U (.head _) V (.tail _ hv) hp
      have hk : (U.plus (sum (L ++ T))).V.pointOrbitRank y - (sum (L ++ T)).V.pointOrbitRank y ≤
          (U.plus V).V.pointOrbitRank y - V.V.pointOrbitRank y := by
        rw [rank_restriction, rank_restriction]
        exact Filtered.rank_mono _ (restriction_le U (L ++ T) V hv)
      have := (bounds U (sum (L ++ T)) x).1
      omega
    have := (U.V.domain_isGreatest (whole B.X)).2 ⟨y, Set.mem_univ _, rfl⟩
    have := (bounds U (sum (L ++ T)) y).2
    omega

end
end ZilberPink.Coordinates.PairLoss

/-!
## Conjugation of orbit dimensions on sublists

The sublist is selected at the starting point and kept fixed when
evaluating ranks at its conjugate. Coefficients are independent of
the point and of the choice of sublist.
-/

namespace ZilberPink.Coordinates.OrbitLoss
open Set Classical WeightedVariation IrreducibleFactors ModelConjugation
noncomputable section
variable {B : ModelObj} {z : B.X}
local notation "W" => WeightedVariation B.M 0
local notation "E" => whole B.X

/-- Keep individual losses and those full factors with a pairwise
dependence for which the moving correspondence argument does not apply. -/
def remainingFactors (H : Finset W) (Y : Subvariety B.X) (x : B.X) : Finset W :=
  H.filter fun U => U.V.pointOrbitRank x ≠ U.V.data.a E ∨ ∃ V ∈ H,
    V.V.data.a E < (U.plus V).V.data.a E ∧
    (U.plus V).V.pointOrbitRank x < U.V.pointOrbitRank x + V.V.pointOrbitRank x ∧
    (V.V.pointOrbitRank x ≠ V.V.data.a E ∨ U.V.data.p Y + V.V.data.p Y ≤
      min (pointHorizontalRank (B := B) U.V x) (pointHorizontalRank (B := B) V.V x))

private theorem same_rank {L T : List W} (h : L.toFinset = T.toFinset) (x : B.X) :
    (sum L).V.pointOrbitRank x = (sum T).V.pointOrbitRank x := by
  have le (A D : List W) (he : A.toFinset ⊆ D.toFinset) :
      (sum A).V.pointOrbitRank x ≤ (sum D).V.pointOrbitRank x := by
    have rep : (sum D).V.LocalHodgeRepresentation (sum A).V :=
      representation_sum _ fun _ hv =>
        (quotient_of_mem (List.mem_toFinset.mp (he (List.mem_toFinset.mpr hv)))).representation
    simpa only [Variation.domain_point] using rep.orbit_le (point x)
  exact le_antisymm (le L T h.le) (le T L h.ge)

/-- The rank gain of a sum at a conjugate is at most the gain
on any sublist containing the remaining factors. -/
theorem parameters_remaining_rank (L : List W) (h : ∀ U ∈ L, NeatFactor (B := B) z U) :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (A : Action B σ) (Y : Subvariety B.X) (x : B.X),
      (∀ U ∈ L, U.V.PeriodCodimAt (B := B) x (U.V.data.p Y)) →
      ∀ K ⊆ L.toFinset, remainingFactors (B := B) L.toFinset Y x ⊆ K →
      (sum L).V.pointOrbitRank (A.e x) - (sum L).V.pointOrbitRank x ≤
        (sum K.toList).V.pointOrbitRank (A.e x) - (sum K.toList).V.pointOrbitRank x := by
  let H := L.toFinset
  have hf (U : ↥H) : NeatFactor (B := B) z U.val := h _ (List.mem_toFinset.mp U.property)
  obtain ⟨S, hS⟩ := parameters_all (fun i : ↥H × ↥H =>
    i.1.val.conjugate_pair_of_horizontal (B := B) i.2.val
      (hf i.1).full (hf i.1).simple (hf i.2).full (hf i.2).simple)
  refine ⟨S, ?_⟩
  intro σ hσ A Y x hp K hk hr
  let D := (H \ K).toList
  have he : (D ++ K.toList).toFinset = L.toFinset := by
    simp only [D, List.toFinset_append, Finset.toList_toFinset]
    exact Finset.sdiff_union_of_subset hk
  have out (U : W) (hu : U ∈ D) : U ∈ H ∧ U ∉ remainingFactors (B := B) H Y x := by
    obtain ⟨hi, ho⟩ := Finset.mem_sdiff.mp (Finset.mem_toList.mp hu)
    exact ⟨hi, fun hx => ho (hr hx)⟩
  have maxU (U : W) (hu : U ∈ D) : U.V.pointOrbitRank x = U.V.data.a E := by
    by_contra hh
    exact (out U hu).2 (Finset.mem_filter.mpr ⟨(out U hu).1, .inl hh⟩)
  rw [← same_rank he (A.e x), ← same_rank he x]
  apply PairLoss.rank_change_le_of_simple_links (B := B) (z := z)
  · intro U hu
    have hU := hf ⟨U, (out U hu).1⟩
    exact ⟨hU.full, hU.simple, maxU U hu⟩
  intro U hu V hv hl
  by_cases hb : V.V.data.a E < (U.plus V).V.data.a E
  · have hU := (out U hu).1
    have hV : V ∈ H := he.le (List.mem_toFinset.mpr hv)
    have hnot : ¬ (V.V.pointOrbitRank x ≠ V.V.data.a E ∨ U.V.data.p Y + V.V.data.p Y ≤
        min (pointHorizontalRank (B := B) U.V x) (pointHorizontalRank (B := B) V.V x)) :=
      fun ho => (out U hu).2 (Finset.mem_filter.mpr ⟨hU, .inr ⟨V, hV, hb, hl, ho⟩⟩)
    push Not at hnot
    exact (hS σ hσ (⟨U, hU⟩, ⟨V, hV⟩) A x _ _ (maxU U hu) hnot.1 hl
      (hp _ (List.mem_toFinset.mp hU)) (hp _ (List.mem_toFinset.mp hV)) hnot.2).2
  have hrep := MovingField.right U V
  have := hrep.orbit_le (point (A.e x))
  have := hrep.increment B.smooth (le_whole (point (A.e x)))
  simp only [Variation.domain_point] at *
  omega

end
end ZilberPink.Coordinates.OrbitLoss
