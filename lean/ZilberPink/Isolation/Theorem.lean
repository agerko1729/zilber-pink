import ZilberPink.Isolation.Selection

/-!
# Zilber–Pink and a denominator bound at isolated points
-/

/-!
## An isolated point test on irreducible factors
-/

namespace ZilberPink.Coordinates.OrbitLoss
open Set Classical WeightedVariation PairLoss IrreducibleFactors PairProjector
noncomputable section
variable {B : ModelObj} {d : ℕ} {z x : B.X} {Y : Subvariety B.X}
local notation "W" => WeightedVariation B.M 0
local notation "S" => whole B.X
local notation "f" => score (w := 0) (point x) S

/-- The dimension used in the size and excess conditions is that
of the input, which preserves the generic orbit dimension. -/
def IsolatedFactorTest (P : (B : ModelObj) → Finset (WeightedVariation B.M 0) →
    Subvariety B.X → Set B.X → Prop) : Prop :=
  ∀ (B : ModelObj) (d : ℕ) (z : B.X) (H : Finset (WeightedVariation B.M 0)) (Y : Subvariety B.X),
    0 < d → sdim Y = d → (∀ U ∈ H, NeatFactor (B := B) z U) → Additive (B := B) H →
    (sum H.toList).V.data.a Y = (sum H.toList).V.data.a (whole B.X) →
    (sum H.toList).V.data.p Y = sdim Y →
    (HighCase (B := B) H → P B H Y (isolatedHigh (B := B) H Y)) ∧
    (LowCase (B := B) z d H ∧ secondLevelSize (B := B) d H → P B H Y (isolatedLow (B := B) H Y))

def IsolatedNondensity : Prop := IsolatedFactorTest fun B _ Y T => ¬ (Y : Set B.X) ⊆ closure T

def IsolatedEstimate : Prop := IsolatedFactorTest fun B H Y T => Bound (B := B) H.toList Y T

def IsolatedFiniteness : Prop := IsolatedFactorTest fun _ _ _ T => T.Finite

theorem isolated_finiteness (h : BKU.Conjecture) : IsolatedFiniteness := by
  have hz := zilberPink_iff_moving_generic_bound.mpr
    (analyticZilberPink_iff_moving.mp (BKU.conjecture_iff_analytic.mp h))
  intro B _ _ H Y _ _ _ _ _ _
  let V := (sum H.toList).V
  have ho := (zilberPink_iff_numerical_nondensity.mp hz).finiteOptima B V
  have hf := V.finite_maximalDropsIn ho Y
  exact ⟨fun _ => hf.subset inter_subset_right, fun _ => hf.subset (fun _ hx => hx.1)⟩

theorem IsolatedEstimate.nondensity (h : IsolatedEstimate) : IsolatedNondensity := by
  intro B d z H Y hd he hf ha hr hp
  obtain ⟨hi, hl⟩ := h B d z H Y hd he hf ha hr hp
  exact ⟨fun hc => (hi hc).nonDense (fun _ hx => hx.2.1),
    fun hc => (hl hc).nonDense (fun _ hx => hx.1.1)⟩

theorem IsolatedFiniteness.estimate (h : IsolatedFiniteness) : IsolatedEstimate := by
  intro B d z H Y hd he hf ha hr hp
  obtain ⟨hi, hl⟩ := h B d z H Y hd he hf ha hr hp
  have bound (T : Set B.X) (hs : T ⊆ (sum H.toList).V.maximalDropsIn Y)
      (ht : T.Finite) : Bound (B := B) H.toList Y T := by
    have hpoint (x : B.X) (hx : x ∈ T) : ∃ N, Witness (B := B) H.toList Y x N := by
      have he := (hs hx).2.1
      rw [Variation.source_defect_point, Variation.source_defect_sdim] at he
      have hl : (sum H.toList).V.data.a (point x) < (sum H.toList).V.data.a Y := by
        rw [Variation.domain_point]
        have : 0 ≤ sdim Y := Int.natCast_nonneg _
        omega
      obtain ⟨N, hN⟩ := of_orbit_drop (B := B) (L := H.toList)
        (show point x ≤ Y from singleton_subset_iff.mpr (hs hx).1) hl
      exact ⟨N, hN x rfl⟩
    letI := ht.to_subtype
    choose M hM using (fun x : ↥T => hpoint x x.property)
    obtain ⟨N, hN⟩ := Finite.exists_le M
    exact ⟨N, fun x hx => (hM ⟨x, hx⟩).mono (hN ⟨x, hx⟩)⟩
  exact ⟨fun hc => bound _ inter_subset_right (hi hc), fun hc => bound _ (fun _ hx => hx.1) (hl hc)⟩

variable {H : Finset (WeightedVariation B.M 0)}

theorem dense_sublist {T : Set B.X} {E : Finset W → Set B.X}
    (hd : (Y : Set B.X) ⊆ closure T) (hs : ∀ x ∈ T, ∃ K ⊆ H, x ∈ E K) :
    ∃ K ⊆ H, (E K).Nonempty ∧ (Y : Set B.X) ⊆ closure (E K) := by
  let F := ↥H.powerset
  have ht : (Y : Set B.X) ⊆ ⋃ i : F, closure (E i.val) := by
    refine hd.trans (closure_minimal ?_ (isClosed_iUnion_of_finite fun _ => isClosed_closure))
    intro x hx
    obtain ⟨K, hk, he⟩ := hs x hx
    exact mem_iUnion.mpr ⟨⟨K, Finset.mem_powerset.mpr hk⟩, subset_closure he⟩
  obtain ⟨K, hK⟩ := Cover.one_member Y.isIrreducible _ (fun _ => isClosed_closure)
    (fun _ hx => mem_iUnion.mp (ht hx))
  refine ⟨K.val, Finset.mem_powerset.mp K.property, ?_, hK⟩
  obtain ⟨x, hx⟩ := Y.isIrreducible.nonempty
  by_contra he
  simpa only [not_nonempty_iff_eq_empty.mp he, closure_empty, mem_empty_iff_false] using hK hx

theorem IsolatedNondensity.low_bound (h : IsolatedNondensity)
    (hf : ∀ U ∈ H, NeatFactor (B := B) z U) (ha : Additive (B := B) H)
    (hl : ∀ U ∈ H, LevelAtMostTwo (B := B) U.V) :
    (sum H.toList).V.BoundsDrops (B := B) S := by
  apply boundsDrops_of_isolated
  intro Y _ hr hd
  obtain ⟨K, hk, ⟨x, hx⟩, hK⟩ := dense_sublist (H := H) (E := fun K => isolatedLow (B := B) K Y)
    hd (fun _ ht => select_isolated_low ht)
  obtain ⟨hp, he⟩ := isolated_full_period hx.1
  let d := (sdim Y).toNat
  have hy : sdim Y = d := (Int.toNat_of_nonneg hp.le).symm
  have hf' : ∀ U ∈ K, NeatFactor (B := B) z U := fun U hu => hf U (hk hu)
  have hr' := rank_eq_subset hr hk
  obtain ⟨hs, hd', _⟩ := isolated_low_size hf' hr' hy hx
  have ha' : Additive (B := B) K := fun L hL => ha L (hL.trans hk)
  obtain ⟨P, _, _⟩ := CodimensionTest.affine_piece B Y
  obtain ⟨t, ht⟩ := (dense_preimage_piece P (fun _ ht => ht.1.1) hK).nonempty
  have hc := secondLevelSize_of_piece P t hf' ha' hr' hy ht
  exact (h B d z K Y (by omega) hy hf' ha' hr' he).2
    ⟨⟨hs, hd', fun U hu => hl U (hk hu)⟩, hc⟩ hK

end
end ZilberPink.Coordinates.OrbitLoss

/-!
## A separated isolated point criterion for Zilber–Pink
-/

namespace ZilberPink.Coordinates.OrbitLoss
open Set Classical WeightedVariation PairLoss IrreducibleFactors PairProjector
noncomputable section
variable {B : ModelObj} {d : ℕ} {z x : B.X} {Y : Subvariety B.X}
local notation "W" => WeightedVariation B.M 0
local notation "S" => whole B.X
local notation "f" => score (w := 0) (point x) S

open private select_first from ZilberPink.OrbitLoss.Selection
variable {H : Finset (WeightedVariation B.M 0)}

private theorem select_isolated_high (hf : ∀ U ∈ H, NeatFactor (B := B) z U)
    (hh : ∀ U ∈ H, Higher (B := B) z U 2)
    (ha : (sum H.toList).V.data.a Y = (sum H.toList).V.data.a S)
    (hx : x ∈ isolatedDrops (B := B) (sum H.toList).V Y) :
    ∃ K ⊆ H, HighCase (B := B) K ∧ x ∈ firstDrops (B := B) K ∩ isolatedDrops (B := B) (sum K.toList).V Y := by
  have hg : 0 < f H := by
    rw [score, loss, Variation.domain_point, ← ha]
    exact sub_pos.mpr hx.2.1
  obtain ⟨K, hk, hc, ht⟩ := select_first hh hf hg.ne'
  have he := ht.1
  rw [score, loss, Variation.domain_point, ← rank_eq_subset ha hk] at he
  refine ⟨K, hk, hc, ht, hx.1, sub_pos.mp he, fun Z hZ hz hr => hx.2.2 Z hZ hz ?_⟩
  have hl := score_mono (B := B) (w := 0) hZ hk
  simp only [score, loss] at hl
  omega

theorem IsolatedNondensity.high_closed (h : IsolatedNondensity)
    (hf : ∀ U ∈ H, NeatFactor (B := B) z U) (ha : Additive (B := B) H)
    (hl : ∀ U ∈ H, ¬ LevelAtMostTwo (B := B) U.V) :
    IsClosed (strictDrops (B := B) (sum H.toList).V) := by
  have hh (U) (hu : U ∈ H) : Higher (B := B) z U 2 := ⟨(hf U hu).full, (hf U hu).simple, hl U hu⟩
  apply (closed_iff_isolated_nondense _).mpr
  intro Y hr _ hd
  let T := fun K : Finset W => firstDrops (B := B) K ∩ isolatedDrops (B := B) (sum K.toList).V Y
  obtain ⟨K, hk, ⟨_, hc, _⟩, hK⟩ := dense_sublist (H := H)
    (E := fun K => {x | HighCase (B := B) K ∧ x ∈ T K}) hd (fun _ hx => select_isolated_high hf hh hr hx)
  have hT : (Y : Set B.X) ⊆ closure (T K) := hK.trans (closure_mono fun _ hx => hx.2)
  have hn := monodromy_above_sum K.toList (fun U hu => hh U (hk (Finset.mem_toList.mp hu)))
  have hr' := rank_eq_subset hr hk
  have hE : (Y : Set B.X) ⊆ closure (isolatedHigh (B := B) K Y) :=
    dense_excess_of_level _ hn hr' inter_subset_right hT
  obtain ⟨y, hy⟩ := Y.isIrreducible.nonempty
  obtain ⟨x, _, hx⟩ := mem_closure_iff.mp (hE hy) univ isOpen_univ (mem_univ y)
  obtain ⟨hp, he⟩ := isolated_full_period hx.2
  let d := (sdim Y).toNat
  have hy' : sdim Y = d := (Int.toNat_of_nonneg hp.le).symm
  exact (h B d z K Y (by omega) hy' (fun U hu => hf U (hk hu))
    (fun L hL => ha L (hL.trans hk)) hr' he).1 hc hE

theorem IsolatedNondensity.conjecture (h : IsolatedNondensity) : BKU.Conjecture := by
  apply conjecture_iff_nondensity.mpr
  intro B d z H _ _ hf ha
  let V := (sum H.toList).V
  constructor
  · intro hh hd
    have hc := h.high_closed hf ha hh.2.2.2
    have hs : firstDrops (B := B) H ⊆ strictDrops (B := B) V := by
      intro x hx
      have ht := hx.1
      rw [score, loss, Variation.domain_point] at ht
      exact sub_pos.mp ht
    obtain ⟨x, _, hx⟩ := (V.domain_isGreatest (whole B.X)).1
    exact hx.not_lt (closure_minimal hs hc (hd x))
  intro hl hd
  obtain ⟨D, hc, ht, hu⟩ := h.low_bound hf ha hl.2.2
  have hs : minimalDrops (B := B) d H ⊆ D := by
    intro x hx
    have he := hx.1.1.2.2
    have hi : (sum H.toList).V.data.e (point x) < (sum H.toList).V.data.e (whole B.X) := by
      rw [Variation.source_defect_point]
      omega
    exact hu _ (le_whole _) hi rfl
  exact ht.not_ge (fun x _ => closure_minimal hs hc (hd x))

/-- Uniformity is required only over the indicated isolated points
of each fixed irreducible input and list. -/
theorem conjecture_iff_isolated_estimate : BKU.Conjecture ↔ IsolatedEstimate :=
  ⟨fun h => (isolated_finiteness h).estimate, fun h => h.nondensity.conjecture⟩

theorem conjecture_iff_isolated_finiteness : BKU.Conjecture ↔ IsolatedFiniteness :=
  ⟨isolated_finiteness, fun h => h.estimate.nondensity.conjecture⟩

theorem conjecture_iff_isolated_nondensity : BKU.Conjecture ↔ IsolatedNondensity :=
  ⟨fun h => (isolated_finiteness h).estimate.nondensity, IsolatedNondensity.conjecture⟩

end
end ZilberPink.Coordinates.OrbitLoss
