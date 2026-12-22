import ZilberPink.BKUAnchorSimpleIdeal
import ZilberPink.BKUFieldPositiveFull
import ZilberPink.BKUMain
import ZilberPink.PairLossSelect
import ZilberPink.PointBounds.Loss

/-!
# Loss from a factor with rationally simple monodromy

At a point with full individual orbit rank, such a factor contributes
either its entire rank or zero over any other system. This dichotomy
controls the step where two summands are needed to increase the loss.
-/

namespace ZilberPink.Coordinates.PairLoss

open WeightedVariation PairGain HodgeSum Classical
noncomputable section
variable {B : ModelObj} {w : ℤ} {z x : B.X}
local notation "W" => WeightedVariation B.M w
local notation "Y" => whole B.X

/-- The independent part of the first point algebra is zero or the whole algebra. -/
theorem simple_axisLeft (U V : W) (hf : U.V.FullMonodromyLie B.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))
    (hx : U.V.pointOrbitRank x = U.V.data.a Y) :
    axisLeft U V x = ⊥ ∨ axisLeft U V x = U.V.pointLieSpace x := by
  have hr : RationalSpace (axisLeft U V x) := by
    intro σ A hA
    apply (mem_left U V x _).mpr
    have hh := ((U.plus V).V.markedGroup_rational ((U.plus V).V.covers x)).map_mem_lie σ
      ((mem_left U V x A).mp hA)
    have he : (block A (0:Mat V.r)).map σ = block (A.map σ) 0 := by
      rw [show (block A (0:Mat V.r)).map σ = block (A.map σ) ((0:Mat V.r).map σ)
        from block_map _ _ σ.toRingHom,show (0:Mat V.r).map σ = 0 by ext;simp]
    exact (iff_of_eq (congrArg (fun T : Mat (U.r+V.r) => T ∈ (U.plus V).V.pointLieSpace x) he)).mp hh
  have hs' := U.V.noProperRationalIdeal_at (B:=B) hs x
  rw [←hf.pointLieSpace_of_max hx] at hs'
  exact hs' _ hr (fun A hA => project_first U V x ((mem_left U V x A).mp hA)) (ideal_left U V x)

theorem simple_increment (U V : W) (hf : U.V.FullMonodromyLie B.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))
    (hx : U.V.pointOrbitRank x = U.V.data.a Y) :
    (U.plus V).V.pointOrbitRank x - V.V.pointOrbitRank x = 0 ∨
      (U.plus V).V.pointOrbitRank x - V.V.pointOrbitRank x = U.V.data.a Y := by
  rw [rank_axisLeft]
  rcases simple_axisLeft U V hf hs hx with he|he
  · left
    rw [he,Filtered.rank,bot_inf_eq,sub_self]
  right
  rw [he]
  exact hx

private theorem plateau (U V T : W) (hf : U.V.FullMonodromyLie B.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))
    (he : loss (U.plus T) (point x) Y = loss T (point x) Y)
    (hp : loss (V.plus T) (point x) Y < loss (U.plus (V.plus T)) (point x) Y) :
    loss (U.plus (V.plus T)) (point x) Y - loss (V.plus T) (point x) Y = U.V.data.a Y := by
  obtain ⟨y,hy,hg⟩ := ((U.plus (V.plus T)).V.domain_isGreatest Y).1
  have hl := MovingField.left U (V.plus T)
  have hr := MovingField.right U (V.plus T)
  have hu := hl.max_of_max B.smooth hy hg
  have hv := hr.max_of_max B.smooth hy hg
  have ht := (hr.trans (MovingField.right V T)).max_of_max B.smooth hy hg
  have hut := (representation_pair hl (hr.trans (MovingField.right V T))).max_of_max B.smooth hy hg
  have hi := simple_increment U (V.plus T) hf hs hu
  have hj := simple_increment U T hf hs hu
  have hle : (U.plus (V.plus T)).V.pointOrbitRank y - (V.plus T).V.pointOrbitRank y ≤
      (U.plus T).V.pointOrbitRank y - T.V.pointOrbitRank y := by
    rw [rank_restriction,rank_restriction,restriction_plus]
    exact Filtered.rank_mono _ inf_le_right
  have h₀ : 0 ≤ (U.plus (V.plus T)).V.pointOrbitRank x - (V.plus T).V.pointOrbitRank x := by
    rw [rank_axisLeft]
    exact Filtered.rank_nonneg _ _
  have h₁ : (U.plus T).V.pointOrbitRank x - T.V.pointOrbitRank x ≤ U.V.pointOrbitRank x := by
    rw [rank_axisLeft]
    exact Filtered.rank_mono _ (fun A hA => project_first U T x ((mem_left U T x A).mp hA))
  have h₂ := (U.V.domain_isGreatest Y).2 ⟨x,Set.mem_univ _,rfl⟩
  simp only [loss,Variation.domain_point] at he hp ⊢
  have hx : U.V.pointOrbitRank x = U.V.data.a Y := by omega
  have := simple_increment U (V.plus T) hf hs hx
  omega

/-- If adding a simple factor only starts to increase the loss after
adjoining another system, the increase is its full generic rank. -/
theorem simple_jump (U V : W) (S : Finset W) (hf : U.V.FullMonodromyLie B.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))
    (he : score (point x) Y (insert U S) = score (point x) Y S)
    (hp : score (point x) Y (insert V S) < score (point x) Y (insert U (insert V S))) :
    score (point x) Y (insert U (insert V S)) - score (point x) Y (insert V S) = U.V.data.a Y := by
  have h (L : List W) := score_list (le_whole (point x)) L
  have h₁ := h (U::S.toList)
  have h₂ := h (V::S.toList)
  have h₃ := h (U::V::S.toList)
  simp only [List.toFinset_cons,Finset.toList_toFinset] at h₁ h₂ h₃
  rw [h₁] at he
  rw [h₂,h₃] at hp ⊢
  exact plateau U V (sum S.toList) hf hs he hp

end
end ZilberPink.Coordinates.PairLoss

/-!
# A smaller set of cases for the uniform projector estimate

When a list has maximum length, only simultaneous disjoint unit
losses with ordinary individual orbit ranks need to be tested.
Shorter lists suffice when many factors have rationally simple
monodromy and generic domain dimension greater than one.
-/

namespace ZilberPink.Coordinates.PairProjector

open WeightedVariation IrreducibleFactors PairLoss Classical
noncomputable section
variable {B : ModelObj}
local notation "W" => WeightedVariation B.M 0
local notation "Y" => whole B.X

def simpleLarge (z : B.X) (U : W) : Prop :=
  NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)) ∧ 2 ≤ U.V.data.a Y

/-- In positive dimension, at the maximum cardinality this test excludes
every rationally simple factor of orbit dimension at least two. -/
def sizeTest (z : B.X) (d : ℕ) (H : Finset W) : Prop :=
  H.card ≤ 2*((d+2)/2) ∨ H.card + (H.filter (simpleLarge (B:=B) z)).card ≤ 2*(d+1)

/-- At maximum size the total loss must be exactly d+1. On every
subset it must count the intact pairs of a single perfect matching. -/
def matchingDrops (d : ℕ) (L : List W) : Set B.X :=
  {x ∈ PointExcess.drops False (sum L).V Y 1 | L.length = 2*(d+1) →
    let f := score (w:=0) (point x) Y
    UnitMatching f L.toFinset ∧ f L.toFinset = (d:ℤ)+1 ∧
      ∀ T ⊆ L.toFinset, 2 * f T = (matched f T).card}

variable {d : ℕ} {z x : B.X}

theorem drops_iff_score (L : List W) (hd : sdim Y = d) :
    x ∈ PointExcess.drops False (sum L).V Y 1 ↔
      (d:ℤ)+1 ≤ score (point x) Y L.toFinset := by
  rw [score_list (le_whole (point x)),loss,Variation.domain_point]
  constructor
  · rintro ⟨_,_,h⟩
    rw [Variation.source_defect_sdim,hd] at h
    omega
  intro h
  refine ⟨Set.mem_univ _,False.elim,?_⟩
  rw [Variation.source_defect_sdim,hd]
  omega

/-- The whole list has excess loss. Every proper subset fails the
excess test at the same point. -/
def minimalDrops (d : ℕ) (H : Finset W) : Set B.X :=
  {x ∈ matchingDrops (B:=B) d H.toList | ∀ T ⊂ H, score (point x) Y T ≤ d}

theorem select_minimal_matching (hd : 0 < d) (he : sdim Y = d) (L : List W)
    (hf : ∀ U ∈ L, U.V.FullMonodromyLie B.smooth z)
    (hx : x ∈ PointExcess.drops False (sum L).V Y 1) :
    ∃ H ⊆ L.toFinset, sizeTest (B:=B) z d H ∧ x ∈ minimalDrops (B:=B) d H := by
  let f := score (w:=0) (point x) Y
  have h₀ : 0 ≤ f ∅ := sub_nonneg.mpr ((sum _).V.domain_mono (le_whole (point x)))
  let F := L.toFinset.powerset.filter (fun H => (d:ℤ)+1 ≤ f H)
  have hF : F.Nonempty := ⟨L.toFinset,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (fun _ h => h),(drops_iff_score L he).mp hx⟩⟩
  obtain ⟨H,hH,hmin⟩ := F.exists_min_image Finset.card hF
  obtain ⟨hH,hh⟩ := Finset.mem_filter.mp hH
  have hs := Finset.mem_powerset.mp hH
  have hm (S : Finset W) (hS : S ⊂ H) : f S < (↑(d+1) : ℤ) := by
    by_contra! h
    have := hmin S (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hS.1.trans hs),h⟩)
    have := Finset.card_lt_card hS
    omega
  have h := le_whole (point x)
  have hmin' (T) (ht : T ⊂ H) : f T ≤ d := by have := hm T ht; omega
  refine ⟨H,hs,?_,⟨(drops_iff_score _ he).mpr (by rwa [Finset.toList_toFinset]),?_⟩,hmin'⟩
  · apply minimal_size (score_mono h) (score_subadditive h) h₀ hh hm
    intro i hi hp j _ S _ he' ht
    have := simple_jump i j S (hf i (List.mem_toFinset.mp (hs hi))) hp.1 he' ht
    have := hp.2
    omega
  intro hc
  simp only [Finset.length_toList] at hc
  simp only [Finset.toList_toFinset]
  exact maximal_matching (n:=d+1) (score_mono h) (score_subadditive h) (by omega) h₀ hc hh hm

theorem select_matching (hd : 0 < d) (he : sdim Y = d) (L : List W)
    (hf : ∀ U ∈ L, U.V.FullMonodromyLie B.smooth z)
    (hx : x ∈ PointExcess.drops False (sum L).V Y 1) :
    ∃ H ⊆ L.toFinset, sizeTest (B:=B) z d H ∧ x ∈ matchingDrops (B:=B) d H.toList := by
  obtain ⟨H,hH,hs,hm,_⟩ := select_minimal_matching hd he L hf hx
  exact ⟨H,hH,hs,hm⟩

/-- On a curve this gives at most two slots, still with loss at least two. -/
theorem select_simple (hd : 0 < d) (he : sdim Y = d) (L : List W)
    (hf : ∀ U ∈ L, U.V.FullMonodromyLie B.smooth z)
    (hg : ∀ U ∈ L, simpleLarge (B:=B) z U)
    (hx : x ∈ PointExcess.drops False (sum L).V Y 1) :
    ∃ H ⊆ L.toFinset, H.card ≤ 2*((d+2)/2) ∧ x ∈ PointExcess.drops False (sum H.toList).V Y 1 := by
  obtain ⟨H,hs,hc,hh⟩ := select_matching hd he L hf hx
  refine ⟨H,hs,?_,hh.1⟩
  have he' : H.filter (simpleLarge (B:=B) z) = H :=
    Finset.filter_eq_self.mpr fun U hu => hg U (List.mem_toFinset.mp (hs hu))
  unfold sizeTest at hc
  rw [he'] at hc
  omega

/-- This estimate remains open. The bound for an admissible list must
be uniform over the indicated points, even if their matchings vary. -/
def MatchingEstimate : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), let A := AffinePrincipal.obj p hp
    ∀ (z : A.X) (K : List (WeightedVariation A.M 0)), 0 < d → K.Nodup →
      sizeTest (B:=A) z d K.toFinset → (∀ T ∈ K, Factor (B:=A) z T) →
      (d:ℤ) < (sum K).V.data.a (whole A.X) →
      Bound (B:=A) K (whole A.X) (matchingDrops (B:=A) d K)

theorem estimate_iff_matching : ComplexEstimate ↔ MatchingEstimate := by
  constructor
  · intro h d p hp A z K hd hk hn hf ha
    have hl : K.length ≤ 2*(d+1) := by
      unfold sizeTest at hn
      rw [List.toFinset_card_of_nodup hk] at hn
      omega
    exact (h d p hp z K hd hk hl hf ha).subset (fun _ hx => hx.1)
  intro h d p hp A z K hd _ _ hf _
  have he : sdim (whole A.X) = d := AffinePrincipal.dimension p hp
  let F := K.toFinset.powerset.filter (sizeTest (B:=A) z d)
  have hb (S : ↥F) : Bound (B:=A) K (whole A.X) (matchingDrops (B:=A) d S.val.toList) := by
    obtain ⟨hS,hs⟩ := Finset.mem_filter.mp S.property
    have ht : S.val.toList ⊆ K := fun _ hu =>
      List.mem_toFinset.mp (Finset.mem_powerset.mp hS (Finset.mem_toList.mp hu))
    by_cases ha : (d:ℤ) < (sum S.val.toList).V.data.a (whole A.X)
    · obtain ⟨N,hN⟩ := h d p hp z S.val.toList hd S.val.nodup_toList
        (by rwa [Finset.toList_toFinset]) (fun _ hu => hf _ (ht hu)) ha
      refine ⟨N,fun x hx => ?_⟩
      obtain ⟨U,hu,V,hv,hc⟩ := hN x hx
      exact ⟨U,ht hu,V,ht hv,hc⟩
    refine ⟨0,fun x hx => ?_⟩
    have hh := hx.1.2.2
    rw [Variation.source_defect_sdim,he] at hh
    have : 0 ≤ (sum S.val.toList).V.pointOrbitRank x := Filtered.rank_nonneg _ _
    omega
  choose M hM using hb
  obtain ⟨N,hN⟩ := (Set.finite_range M).bddAbove
  refine ⟨N,fun x hx => ?_⟩
  obtain ⟨H,hs,ht,hh⟩ := select_matching hd he K (fun U hu => (hf U hu).full) hx
  let S : ↥F := ⟨H,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,ht⟩⟩
  exact (hM S x hh).mono (hN ⟨S,rfl⟩)

theorem conjecture_iff_matching : BKU.Conjecture ↔ MatchingEstimate :=
  BKU.conjecture_iff_projectors.trans estimate_iff_matching

end
end ZilberPink.Coordinates.PairProjector
