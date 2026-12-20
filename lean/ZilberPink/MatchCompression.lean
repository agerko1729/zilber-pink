import ZilberPink.MatchGap

/-!
# Deleting redundant factors from a pointwise comparison
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open PairGain WeightedVariation ModelObj
namespace ShortPower

variable {A B : ModelObj} {w : ℤ}

variable (U : WeightedVariation A.M w) (x : A.X)

/-- The length is at most the orbit dimension of the source minus
the dimension still gained after adjoining the source. No bound
on the ranks of the individual target systems is needed. -/
theorem compress (L : List (WeightedVariation A.M w)) :
    ∃ K : List (WeightedVariation A.M w), K.Sublist L ∧
      restriction U (sum L) x ≤ restriction U (sum K) x ∧ gap U (sum L) x = gap U (sum K) x ∧
      (K.length : ℤ) + gap U (sum K) x ≤ U.V.pointOrbitRank x := by
  induction L with
  | nil =>
    refine ⟨[],List.Sublist.refl _,le_rfl,rfl,?_⟩
    simpa only [List.length_nil,Nat.cast_zero,zero_add] using (gap_bounds U (sum []) x).2
  | cons W L ih =>
    obtain ⟨K,hk,hr,he,hn⟩ := ih
    let T := W.plus (sum K)
    have hi : restriction U (sum (W::L)) x ≤ restriction U T x := by
      change restriction U (W.plus (sum L)) x ≤ restriction U (W.plus (sum K)) x
      rw [restriction_plus,restriction_plus]
      exact inf_le_inf_left _ hr
    have hh : restriction U T x ≤ restriction U (sum K) x := by
      rw [show T = W.plus (sum K) from rfl,restriction_plus]
      exact inf_le_right
    have hg : gap U (sum (W::L)) x = gap U T x := gap_congr U _ _ W x hr he
    rcases (gap_le U _ _ x hh).eq_or_lt with ht|ht
    · exact ⟨K,hk.cons W,hi.trans hh,hg.trans ht,hn⟩
    refine ⟨W::K,hk.cons_cons W,hi,hg,?_⟩
    change ((K.length+1 : ℕ) : ℤ) + gap U T x ≤ U.V.pointOrbitRank x
    omega

end ShortPower
end
end ZilberPink.Coordinates
