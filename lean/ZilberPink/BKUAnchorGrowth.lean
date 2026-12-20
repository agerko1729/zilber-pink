import ZilberPink.BKUAnchorChoose

/-!
# A growth obstruction to infinitely many optimal singletons
-/

namespace ZilberPink.Coordinates.RelativeExcess

open Function Set Filter
open scoped Topology
noncomputable section

open ProjectiveModel OwnEnvelope

open ModelObj WeightedVariation
variable {B : ModelObj} {w : ℤ} (hb : B.M.StableOverAlgebraics) (W : WeightedVariation B.M w)

/-- In any sufficiently long list of distinct optimal points some
sublist has joint own excess less than its length. The empty
sublist cannot pass the strict test. -/
def GrowthTest : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ l : List B.X, l.length = n → l.Nodup → (∀ x ∈ l, x ∈ points W) →
    ∃ k, List.Sublist k l ∧ value hb W k < (k.length : ℤ)

theorem growth_of_finite (h : (points W).Finite) : GrowthTest hb W := by
  classical
  refine ⟨h.toFinset.card+1,by omega,fun l hl hd hm => ?_⟩
  have ht := Finset.card_le_card (show l.toFinset ⊆ h.toFinset from
    fun x hx => h.mem_toFinset.mpr (hm x (List.mem_toFinset.mp hx)))
  rw [List.toFinset_card_of_nodup hd,hl] at ht
  omega

theorem finite_iff_growth (h : RationalSweep.ArithmeticTest) : (points W).Finite ↔ GrowthTest hb W := by
  refine ⟨growth_of_finite hb W,?_⟩
  rintro ⟨n,_,hn⟩
  by_contra hf
  obtain ⟨l,hl,hd,hm,hi⟩ := exists_list hb W h hf n
  obtain ⟨k,hk,ht⟩ := hn l hl hd hm
  exact ht.not_ge (length_le_value hb W (increases_sublist hb W hk hi))

/-- Test only embedded weight-one systems on rational principal opens. -/
def RationalGrowth : Prop :=
  ∀ E : EmbeddedSystem, ∀ he : E.RationalBase, GrowthTest (B:=E.B) he.stable E.W

theorem rational_iff_growth : RationalPointTest ↔ PairProjector.ArithmeticEstimate ∧ RationalGrowth := by
  refine ⟨fun h => ⟨(PairProjector.rational_iff_estimates.mp h).1,fun E he => growth_of_finite
    (B:=E.B) he.stable E.W (h E he)⟩,?_⟩
  rintro ⟨ha,hg⟩ E he
  exact (finite_iff_growth (B:=E.B) he.stable E.W (PairProjector.arithmetic_iff_estimate.mpr ha)).mpr (hg E he)

end
end ZilberPink.Coordinates.RelativeExcess
