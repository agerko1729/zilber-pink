import ZilberPink.OrbitLoss.Pairs
import ZilberPink.OrbitLoss.Codimension

/-!
# Separating losses by adjoint level

Split the moving summands into two lists according to adjoint Hodge
level. Retain the stationary part in both. Off the locus of strict
loss for the higher-level list with the stationary part, deleting
all the higher-level slots preserves the exact joint loss. This
holds in every base dimension.
-/

namespace ZilberPink.Coordinates.OrbitLoss

open Classical WeightedVariation PairLoss Set
noncomputable section

variable {B : ModelObj} {w : ℤ} {z : B.X} (x : B.X)
local notation "W" => WeightedVariation B.M w
local notation "Y" => whole B.X
local notation "f" => score (w := w) (point x) Y

def strictDrops {r : ℕ} (V : Variation B.M r) : Set B.X :=
  {x | V.pointOrbitRank x < V.data.a Y}

/-- Full, rationally simple infinitesimal monodromy and an adjoint
Hodge type with |p| > k. No neatness or splitting over ℂ is required. -/
structure Higher (z : B.X) (U : W) (k : ℤ) : Prop where
  full : U.V.FullMonodromyLie B.smooth z
  simple : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z))
  higher : ¬LevelAtMost (B := B) U.V k

private theorem singleton (U : W) : f {U} = U.V.data.a Y - U.V.pointOrbitRank x := by
  rw [score_singleton (le_whole _), loss, Variation.domain_point]

private theorem nonneg (S : Finset W) : 0 ≤ f S :=
  sub_nonneg.mpr ((sum _).V.domain_mono (le_whole _))

private theorem zero_sub {S T : Finset W} (h : S ⊆ T) (he : f T = 0) : f S = 0 :=
  le_antisymm ((score_mono (le_whole _) h).trans_eq he) (nonneg x _)

theorem stationary (C : W) (hc : C.V.data.p Y = 0) : f {C} = 0 := by
  rw [singleton, C.V.orbit_of_max_group_smooth B.smooth (mem_univ x)
    (C.V.dimPointLie_eq_of_period_zero_smooth B.smooth hc (mem_univ x)), sub_self]

/-- Loss one cannot occur on a collection of higher-level summands
even relative to an arbitrary collection with no loss at this point. -/
theorem higher_ne_one (H C : Finset W) (hh : ∀ U ∈ H, Higher z U 1)
    (hc : f C = 0) : f (H ∪ C) ≠ 1 := by
  intro he
  have cap {S : Finset W} (h : S ⊆ H ∪ C) : f S ≤ 1 :=
    (score_mono (le_whole _) h).trans_eq he
  have hs (U : W) (hu : U ∈ H ∪ C) : f {U} = 0 := by
    rcases Finset.mem_union.mp hu with hv|hv
    · have ht := hh _ hv
      have ha : f {U} ≠ 1 := by
        rw [singleton]
        exact fun hd => ht.higher (level_of_unit_loss U.V ht.full ht.simple hd)
      have := cap (Finset.singleton_subset_iff.mpr hu)
      have := nonneg x {U}
      omega
    exact zero_sub x (Finset.singleton_subset_iff.mpr hv) hc
  have h₀ : f ∅ = 0 := zero_sub x (Finset.empty_subset _) hc
  have no (U V : W) (hu : U ∈ H) (hv : V ∈ H ∪ C) : f {U, V} ≤ 0 := by
    have ht := hh _ hu
    have hu' : U ∈ H ∪ C := Finset.mem_union_left _ hu
    by_contra! hp
    have hl := cap (Finset.insert_subset hu' (Finset.singleton_subset_iff.mpr hv))
    have hd : (U.plus V).V.data.a Y - (U.plus V).V.data.a (point x) = 1 := by
      rw [score_pair (le_whole _), loss] at hp hl
      omega
    obtain ⟨T, hT, he, y, hy, hr, hg⟩ := horizontal_at_unit_loss (U.plus V).V hd
    have ho (S : W) (hs' : S ∈ H ∪ C) (hm : (U.plus V).V.LocalHodgeRepresentation S.V) :
        S.V.pointOrbitRank y = S.V.data.a Y := by
      have h₁ := hs _ hs'
      rw [score_singleton (le_whole _), loss] at h₁
      have h₂ := S.V.domain_mono hT
      have h₃ := S.V.domain_mono (le_whole T)
      have h₄ := hm.max_of_max B.smooth hy hr
      omega
    exact ht.higher (level_of_pair_drop U V ht.full ht.simple
      (ho U hu' (MovingField.left U V)) (ho V hv (MovingField.right U V)) (by omega) hg)
  have h := le_whole (point x)
  obtain ⟨i, hi, j, hj, ht⟩ := increase_pair (score_mono h) (score_subadditive h)
    (Finset.empty_subset (H ∪ C)) (show f ∅ < f (H ∪ C) by omega)
  change f ∅ < f {i, j} at ht
  rcases Finset.mem_union.mp hi with hu|hu
  · exact ht.not_ge ((no i j hu hj).trans_eq h₀.symm)
  rcases Finset.mem_union.mp hj with hv|hv
  · rw [Finset.pair_comm] at ht
    exact ht.not_ge ((no j i hv hi).trans_eq h₀.symm)
  rw [zero_sub x (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)) hc, h₀] at ht
  exact lt_irrefl _ ht

/-- If the high-level part loses nothing with the common summands,
all the loss occurs in the other part with those same common summands. -/
theorem loss_eq_low (H L C : Finset W) {k : ℤ}
    (hh : ∀ U ∈ H, Higher z U k) (hl : ∀ U ∈ L, LevelAtMost (B := B) U.V k)
    (hc : f (H ∪ C) = 0) : f (H ∪ L ∪ C) = f (L ∪ C) := by
  have h := le_whole (point x)
  have small (U : W) (hu : U ∈ H) (K : Finset W) (hk : K ⊆ L) :
      f (insert U K) ≤ f K := by
    have h₁ : f {U} = 0 := zero_sub x (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ hu)) hc
    induction K using Finset.induction_on with
    | empty => exact h₁.le.trans (nonneg x ∅)
    | @insert V K hv ih =>
      have he := ih ((Finset.subset_insert V K).trans hk)
      have hp := hh U hu
      have hs := score_subadditive h U {V} K
      rw [Finset.singleton_union] at hs
      have hm : U.V.pointOrbitRank x = U.V.data.a Y := by rw [singleton] at h₁; omega
      have := mixed_pair_of_level U V hp.full hp.simple hp.higher (hl V (hk (Finset.mem_insert_self ..))) hm
      omega
  have add (T : Finset W) (ht : T ⊆ H) : f (L ∪ (T ∪ C)) ≤ f (L ∪ C) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert U T hu ih =>
      have hj := ih ((Finset.subset_insert U T).trans ht)
      have hU := ht (Finset.mem_insert_self ..)
      have hs := score_subadditive h U L (T ∪ C)
      have hK : f (insert U (T ∪ C)) = 0 := zero_sub x (by
        rw [←Finset.insert_union]
        exact Finset.union_subset_union ht (fun _ h => h)) hc
      have := nonneg x (T ∪ C)
      have := small U hU L (fun _ h => h)
      rw [Finset.insert_union, Finset.union_insert]
      omega
  rw [Finset.union_comm H L, Finset.union_assoc]
  exact le_antisymm (add H (fun _ h => h))
    (score_mono h (Finset.union_subset_union (fun _ h => h) Finset.subset_union_right))

/-- Exact separation at threshold two, including stationary terms in
both tests. The first test uses only a *strict* drop. -/
theorem two_iff (H L C : Finset W)
    (hh : ∀ U ∈ H, Higher z U 1) (hl : ∀ U ∈ L, LevelAtMostOne (B := B) U.V)
    (hc : f C = 0) :
    2 ≤ f (H ∪ L ∪ C) ↔ 0 < f (H ∪ C) ∨ 2 ≤ f (L ∪ C) := by
  by_cases hn : f (H ∪ C) = 0
  · rw [loss_eq_low x H L C hh hl hn, hn]
    simp
  have := nonneg x (H ∪ C)
  have := higher_ne_one x H C hh hc
  have hr : f (H ∪ C) ≤ f (H ∪ L ∪ C) :=
    score_mono (le_whole _) (Finset.union_subset_union Finset.subset_union_left (fun _ h => h))
  omega

end
end ZilberPink.Coordinates.OrbitLoss
