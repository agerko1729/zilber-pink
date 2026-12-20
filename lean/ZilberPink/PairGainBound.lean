import ZilberPink.PairGainDense

/-!
# A two-point criterion for the joint growth estimate

The left side compares two fibers anywhere in the input.
On the right it suffices to find two fibers in the dense set.
-/

namespace ZilberPink.Coordinates.JointGrowth

open Set
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w) (Y : Subvariety B.X)

/-- The maximum attainable second-fiber increment is the
same for every choice of the first fiber on the input. -/
theorem pair_max {u : B.X} (hu : u ∈ (Y : Set B.X)) : IsGreatest (gain W [u] '' (Y : Set B.X)) (slope W Y) := by
  rw [← width_one W Y hu]
  exact ⟨width_attained W Y Y.isIrreducible.1 [u],by rintro _ ⟨v,hv,rfl⟩;exact gain_le_width W Y [u] hv⟩

def PairBound (arith : Prop) (k : ℤ) : Prop :=
  ∀ (S : Set B.X), (∀ x ∈ S, Allowed Y arith x) → (Y : Set B.X) ⊆ closure S →
    ∀ u ∈ (Y : Set B.X), ∀ v ∈ (Y : Set B.X),
      ∃ x ∈ S, ∃ y ∈ S, gain W [u] v ≤ gain W [x] y + sdim Y + k

theorem bound_iff_pair (arith : Prop) (k : ℤ) : Bound W Y arith k ↔ PairBound W Y arith k := by
  constructor
  · intro h S hS hs u hu v hv
    have hb := h S (fun x hx => (hS x hx).1) hs (fun t x hx => (hS x hx).2 t)
    have hm := (pair_max W Y hu).2 ⟨v,hv,rfl⟩
    have hn := nonempty_of_dense hs
    obtain ⟨x,hx⟩ := hn
    obtain ⟨y,hy,he⟩ := width_attained W S ⟨x,hx⟩ [x]
    have hl := slope_le_width W S ⟨x,hx⟩ [x]
    exact ⟨x,hx,y,hy,by omega⟩
  intro h S hS hs ha
  obtain ⟨T,hT,hd,he⟩ := dense_pair_bound W hs
  obtain ⟨u,hu⟩ := Y.isIrreducible.1
  obtain ⟨v,hv,hmax⟩ := (pair_max W Y hu).1
  obtain ⟨x,hx,y,hy,hm⟩ := h T (fun z hz => ⟨hS (hT hz),fun t => ha t z (hT hz)⟩) hd u hu v hv
  have hb := he x hx y hy
  omega

theorem bound_iff_one (arith : Prop) (k : ℤ) :
    Bound W Y arith k ↔ ∀ x, Allowed Y arith x → ¬ PointExcess.Dense arith (adjoin W [x]).V Y (k+1) := by
  refine ⟨fun h x _ => (bound_iff W Y arith k).mp h [x],fun h S hS hs ha => ?_⟩
  obtain ⟨T,hT,hd,he⟩ := dense_pair_bound W hs
  obtain ⟨x,hx⟩ := nonempty_of_dense hd
  have hu : Allowed Y arith x := ⟨hS (hT hx),fun t => ha t x (hT hx)⟩
  by_contra! hn
  apply h x hu (hd.trans (closure_mono ?_))
  intro y hy
  refine ⟨hS (hT hy),fun t => ha t y (hT hy),?_⟩
  have hb := he x hx y hy
  rw [gain_eq] at hb
  rw [Variation.source_defect_sdim,adjoin_domain W hu.1 List.mem_cons_self]
  omega

open AffinePrincipal AffinePrincipal.Incidence

def ComplexPairs (f : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), let B := obj p hp
    ∀ W : WeightedVariation B.M 0, PointExcess.HasMonodromyRanks W → 4 ≤ W.r → 0 < d →
    W.V.data.p (whole B.X) = d → ∀ S : Set B.X, Dense S →
      ∃ x ∈ S, ∃ y ∈ S, W.V.data.a (whole B.X) ≤ gain W [x] y + d + f (d + W.r)

def RationalPairs (arith : Prop) (f : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (q : RatPol d) (hq : q ≠ 0), let B := openObj q hq
    ∀ W : WeightedVariation B.M 0, PointExcess.HasMonodromyRanks W → 4 ≤ W.r → 0 < d →
    ∀ Y, PointExcess.Input arith W.V Y → PairBound W Y arith (f (d + W.r))

variable {f : ℕ → ℕ}

theorem analyticZilberPink_iff_pairs (hf : PointExcess.SmallOnRays f) :
    AnalyticZilberPink ↔ ComplexPairs f := by
  rw [analyticZilberPink_iff hf]
  constructor
  · intro h d p hp B W hm hr hd he S hs
    have hu : W.V.data.a (whole B.X) ≤ slope W S + d + f (d + W.r) := h d p hp W hm hr hd he S hs
    obtain ⟨x,hx⟩ := hs.nonempty
    obtain ⟨y,hy,hh⟩ := width_attained W S hs.nonempty [x]
    have ht := slope_le_width W S hs.nonempty [x]
    exact ⟨x,hx,y,hy,by omega⟩
  intro h d p hp B W hm hr hd he S hs
  obtain ⟨T,_,ht,hh⟩ := dense_pair_bound W (Y:=whole B.X) (fun x _ => hs x)
  obtain ⟨x,hx,y,hy,hu⟩ := h d p hp W hm hr hd he T (fun z => ht (mem_univ z))
  change W.V.data.a (whole B.X) ≤ gain W [x] y + d + f (d + W.r) at hu
  have hk := hh x hx y hy
  omega

private theorem rational_growth_iff_pairs (arith : Prop) : RationalGrowth arith f ↔ RationalPairs arith f := by
  constructor
  · intro h d q hq B W hm hr hd Y hy
    exact (bound_iff_pair W Y arith _).mp (h d q hq W hm hr hd Y hy)
  intro h d q hq B W hm hr hd Y hy
  exact (bound_iff_pair W Y arith _).mpr (h d q hq W hm hr hd Y hy)

theorem rationalPointTest_iff_pairs (hf : PointExcess.SmallOnRays f) :
    RationalPointTest ↔ RationalPairs False f := (rationalPointTest_iff hf).trans (rational_growth_iff_pairs False)

theorem arithmeticTest_iff_pairs (hf : PointExcess.SmallOnRays f) :
    RationalSweep.ArithmeticTest ↔ RationalPairs True f := (arithmeticTest_iff hf).trans (rational_growth_iff_pairs True)

end
end ZilberPink.Coordinates.JointGrowth
