import ZilberPink.ZariskiSamplesGains

/-!
# An estimate just on Zariski generic sequences of equal rank increments
-/

namespace ZilberPink.Coordinates.JointGrowth

open Set Function ZariskiSamples
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w) (Y : Subvariety B.X)

def Allowed (arith : Prop) (x : B.X) : Prop :=
  x ∈ (Y : Set B.X) ∧ (arith → Chow.DefinedOverAlgebraics B.M.chow {x})

def SequenceBound (arith : Prop) (k : ℤ) : Prop :=
  ∀ (L : List B.X) (a : ℕ → B.X) (t : ℤ), (∀ x ∈ L, Allowed Y arith x) → (∀ n, Allowed Y arith (a n)) →
    Injective a → Generic Y a → EqualGains W L a t → slope W Y - t ≤ sdim Y + k

theorem bound_iff_sequence (arith : Prop) {k : ℤ} (hk : 0 ≤ k) :
    Bound W Y arith k ↔ SequenceBound W Y arith k := by
  constructor
  · intro h L a t _ ha _ he hg
    have hm := h (range a) (range_subset_iff.mpr he.1) he.dense (by rintro hh _ ⟨n,rfl⟩;exact (ha n).2 hh)
    obtain ⟨x,⟨n,rfl⟩,hw⟩ := width_attained W (range a) (range_nonempty a) L
    have hu := slope_le_width W (range a) (range_nonempty a) L
    rw [gain_of_equalGains W hg n] at hw
    omega
  intro h S hS hs ha
  by_cases hY : (Y : Set B.X).Finite
  · have he : S = (Y : Set B.X) := hS.antisymm (hs.trans (hY.subset hS).isClosed.closure_subset)
    rw [he,sub_self]
    exact add_nonneg (Int.natCast_nonneg _) hk
  obtain ⟨L,a,t,hL,hr,hi,hg,he,_,ht⟩ := exists_equalGains W hY hS hs
  have hu (x : B.X) (hx : x ∈ S) : Allowed Y arith x := ⟨hS hx,fun hh => ha hh x hx⟩
  have hm := h L a t (fun x hx => hu x (hL x hx)) (fun n => hu _ (hr (mem_range_self n))) hi hg he
  omega

open AffinePrincipal AffinePrincipal.Incidence

def ComplexSequences (f : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), let B := obj p hp
    ∀ W : WeightedVariation B.M 0, PointExcess.HasMonodromyRanks W → 4 ≤ W.r → 0 < d →
    W.V.data.p (whole B.X) = d → ∀ (L : List B.X) (a : ℕ → B.X) (t : ℤ),
      Injective a → Generic (whole B.X) a → EqualGains W L a t →
      W.V.data.a (whole B.X) ≤ t + d + f (d + W.r)

def RationalSequences (arith : Prop) (f : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (q : RatPol d) (hq : q ≠ 0), let B := openObj q hq
    ∀ W : WeightedVariation B.M 0, PointExcess.HasMonodromyRanks W → 4 ≤ W.r → 0 < d →
    ∀ Y, PointExcess.Input arith W.V Y → SequenceBound W Y arith (f (d + W.r))

variable {f : ℕ → ℕ}

theorem analyticZilberPink_iff_sequences (hf : PointExcess.SmallOnRays f) :
    AnalyticZilberPink ↔ ComplexSequences f := by
  rw [analyticZilberPink_iff hf]
  constructor
  · intro h d p hp B W hm hr hd he L a t _ ha hg
    have hv : W.V.data.a (whole B.X) ≤ slope W (range a) + d + f (d + W.r) :=
      h d p hp W hm hr hd he (range a) (fun x => ha.dense (mem_univ x))
    obtain ⟨x,⟨n,rfl⟩,hw⟩ := width_attained W (range a) (range_nonempty a) L
    have hu := slope_le_width W (range a) (range_nonempty a) L
    rw [gain_of_equalGains W hg n] at hw
    omega
  intro h d p hp B W hm hr hd he S hs
  have hu : SequenceBound W (whole B.X) False (f (d + W.r)) := by
    intro L a t _ _ hi ha hg
    have ht : W.V.data.a (whole B.X) ≤ t + d + f (d + W.r) := h d p hp W hm hr hd he L a t hi ha hg
    obtain ⟨z,hF,_⟩ := hm
    rw [show (whole B.X : Set B.X) = univ from rfl,slope_eq_of_full W hF,dimension]
    omega
  have hh := (bound_iff_sequence W _ False (Int.natCast_nonneg _)).mpr hu S (subset_univ _) (fun x _ => hs x) False.elim
  obtain ⟨z,hF,_⟩ := hm
  rw [show (whole B.X : Set B.X) = univ from rfl,slope_eq_of_full W hF,dimension] at hh
  omega

private theorem rational_growth_iff_sequences (arith : Prop) : RationalGrowth arith f ↔ RationalSequences arith f := by
  constructor
  · intro h d q hq B W hm hr hd Y hy
    exact (bound_iff_sequence W Y arith (Int.natCast_nonneg _)).mp (h d q hq W hm hr hd Y hy)
  intro h d q hq B W hm hr hd Y hy
  exact (bound_iff_sequence W Y arith (Int.natCast_nonneg _)).mpr (h d q hq W hm hr hd Y hy)

theorem rationalPointTest_iff_sequences (hf : PointExcess.SmallOnRays f) :
    RationalPointTest ↔ RationalSequences False f :=
  (rationalPointTest_iff hf).trans (rational_growth_iff_sequences False)

theorem arithmeticTest_iff_sequences (hf : PointExcess.SmallOnRays f) :
    RationalSweep.ArithmeticTest ↔ RationalSequences True f :=
  (arithmeticTest_iff hf).trans (rational_growth_iff_sequences True)

end
end ZilberPink.Coordinates.JointGrowth
