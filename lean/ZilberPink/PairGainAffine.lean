import ZilberPink.PairGainSequence

/-!
# The open estimates with no initial frozen list

Only injective sequences outside every proper closed subset
eventually, with an affine orbit dimension formula shared by
all nonempty finite subsequences, have to be tested.
-/

namespace ZilberPink.Coordinates.JointGrowth

open Set Function ZariskiSamples
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w) (Y : Subvariety B.X)

def AffineBound (arith : Prop) (k : ℤ) : Prop :=
  ∀ (a : ℕ → B.X) (c t : ℤ), (∀ n, Allowed Y arith (a n)) →
    Injective a → Generic Y a → AffineRanks W a c t → slope W Y - t ≤ sdim Y + k

theorem slope_le_of_affineRanks {a : ℕ → B.X} {c t : ℤ} (he : AffineRanks W a c t) :
    slope W (range a) ≤ t := by
  obtain ⟨x,⟨n,rfl⟩,hw⟩ := width_attained W (range a) (range_nonempty a) [a 0]
  refine ((slope_le_width W (range a) (range_nonempty a) [a 0]).trans_eq hw.symm).trans ?_
  cases n with
  | zero =>
    rw [gain_zero_of_mem W List.mem_cons_self]
    exact (gain_nonneg W [a 0] (a 1)).trans_eq (gain_of_affineRanks W he Nat.zero_lt_one)
  | succ n => exact (gain_of_affineRanks W he (Nat.zero_lt_succ n)).le

theorem bound_iff_affine (arith : Prop) {k : ℤ} (hk : 0 ≤ k) :
    Bound W Y arith k ↔ AffineBound W Y arith k := by
  constructor
  · intro h a c t ha _ he hg
    have hm := h (range a) (range_subset_iff.mpr he.1) he.dense (by rintro hh _ ⟨n,rfl⟩;exact (ha n).2 hh)
    have hu := slope_le_of_affineRanks W hg
    omega
  intro h S hS hs ha
  by_cases hY : (Y : Set B.X).Finite
  · have he : S = (Y : Set B.X) := hS.antisymm (hs.trans (hY.subset hS).isClosed.closure_subset)
    rw [he,sub_self]
    exact add_nonneg (Int.natCast_nonneg _) hk
  obtain ⟨a,c,t,hr,hi,hg,he,_,ht⟩ := exists_affineRanks W hY hS hs
  have hu (x : B.X) (hx : x ∈ S) : Allowed Y arith x := ⟨hS hx,fun hh => ha hh x hx⟩
  have hm := h a c t (fun n => hu _ (hr (mem_range_self n))) hi hg he
  omega

open AffinePrincipal AffinePrincipal.Incidence

def ComplexAffineRanks (f : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), let B := obj p hp
    ∀ W : WeightedVariation B.M 0, PointExcess.HasMonodromyRanks W → 4 ≤ W.r → 0 < d →
    W.V.data.p (whole B.X) = d → ∀ (a : ℕ → B.X) (c t : ℤ),
      Injective a → Generic (whole B.X) a → AffineRanks W a c t →
      W.V.data.a (whole B.X) ≤ t + d + f (d + W.r)

def RationalAffineRanks (arith : Prop) (f : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (q : RatPol d) (hq : q ≠ 0), let B := openObj q hq
    ∀ W : WeightedVariation B.M 0, PointExcess.HasMonodromyRanks W → 4 ≤ W.r → 0 < d →
    ∀ Y, PointExcess.Input arith W.V Y → AffineBound W Y arith (f (d + W.r))

variable {f : ℕ → ℕ}

theorem analyticZilberPink_iff_affineRanks (hf : PointExcess.SmallOnRays f) :
    AnalyticZilberPink ↔ ComplexAffineRanks f := by
  rw [analyticZilberPink_iff hf]
  constructor
  · intro h d p hp B W hm hr hd he a c t _ ha hg
    have hv : W.V.data.a (whole B.X) ≤ slope W (range a) + d + f (d + W.r) :=
      h d p hp W hm hr hd he (range a) (fun x => ha.dense (mem_univ x))
    have hu := slope_le_of_affineRanks W hg
    omega
  intro h d p hp B W hm hr hd he S hs
  have hu : AffineBound W (whole B.X) False (f (d + W.r)) := by
    intro a c t _ hi ha hg
    have ht : W.V.data.a (whole B.X) ≤ t + d + f (d + W.r) := h d p hp W hm hr hd he a c t hi ha hg
    obtain ⟨z,hF,_⟩ := hm
    rw [show (whole B.X : Set B.X) = univ from rfl,slope_eq_of_full W hF,dimension]
    omega
  have hh := (bound_iff_affine W _ False (Int.natCast_nonneg _)).mpr hu S (subset_univ _) (fun x _ => hs x) False.elim
  obtain ⟨z,hF,_⟩ := hm
  rw [show (whole B.X : Set B.X) = univ from rfl,slope_eq_of_full W hF,dimension] at hh
  omega

private theorem rational_growth_iff_affine (arith : Prop) : RationalGrowth arith f ↔ RationalAffineRanks arith f := by
  constructor
  · intro h d q hq B W hm hr hd Y hy
    exact (bound_iff_affine W Y arith (Int.natCast_nonneg _)).mp (h d q hq W hm hr hd Y hy)
  intro h d q hq B W hm hr hd Y hy
  exact (bound_iff_affine W Y arith (Int.natCast_nonneg _)).mpr (h d q hq W hm hr hd Y hy)

theorem rationalPointTest_iff_affineRanks (hf : PointExcess.SmallOnRays f) :
    RationalPointTest ↔ RationalAffineRanks False f :=
  (rationalPointTest_iff hf).trans (rational_growth_iff_affine False)

theorem arithmeticTest_iff_affineRanks (hf : PointExcess.SmallOnRays f) :
    RationalSweep.ArithmeticTest ↔ RationalAffineRanks True f :=
  (arithmeticTest_iff hf).trans (rational_growth_iff_affine True)

end
end ZilberPink.Coordinates.JointGrowth
