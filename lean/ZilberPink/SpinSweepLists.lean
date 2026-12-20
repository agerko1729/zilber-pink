import ZilberPink.SpinSweepSplit

/-! From pairs of moving ternary systems to small sums and full local representations. -/

namespace ZilberPink.Coordinates.SpinSweep

open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ}

def TernaryPairs (B : ModelObj) : Prop :=
  ∀ A D : WeightedVariation B.M 0, Ternary A → Ternary D → (A.plus D).V.ArithmeticSpecials

namespace TernaryPairs

variable (h : TernaryPairs B) (hb : B.M.StableOverAlgebraics)

include h hb

theorem ternary_specials (K : List (WeightedVariation B.M 0)) (hk : ∀ U ∈ K, Ternary U) :
    (sum K).V.ArithmeticSpecials :=
  (PairDrop.arithmetic_iff hb K).mpr fun A ha D hd => h A D (hk A ha) (hk D hd)

theorem list_specials (L : List (WeightedVariation B.M w))
    (hl : ∀ U ∈ L, U.r ≤ 3 ∧ 0 < U.V.data.p (whole B.X)) : (sum L).V.ArithmeticSpecials := by
  obtain ⟨K,hK,he⟩ := ternary_list L hl
  exact he.specials (h.ternary_specials hb K hK)

variable (L : List (WeightedVariation B.M w)) (hl : ∀ U ∈ L, SmallMoving U)
    {r : ℕ} {T : Variation B.M r} {z : B.X} (hq : (sum L).V.LocalHodgeRepresentation T)

include hl hq

theorem full_specials (hw : T.weight = 0) (ht : T.FullMonodromyLie B.smooth z) : T.ArithmeticSpecials := by
  obtain ⟨K,C,hK,hC,he⟩ := separate L hl
  exact he.full_specials hC hq hw ht (h.ternary_specials hb K hK)

theorem moving_specials (D : T.MonodromySplit B.smooth z) : D.moving.variation.ArithmeticSpecials :=
  h.full_specials hb L hl (hq.trans (T.endSubsystem_representation B.smooth z D.moving)) rfl D.fullLie

theorem filling_specials (hp : T.data.a (whole B.X) ≤ T.data.p (whole B.X)) : T.ArithmeticSpecials := by
  obtain ⟨D⟩ := T.exists_monodromySplit_smooth B.smooth (Classical.arbitrary B.X)
  let W : WeightedVariation B.M T.weight := ⟨r,T,rfl⟩
  exact (Preserves.moving (U:=W) D hp).specials (h.moving_specials hb L hl hq D)

end TernaryPairs

theorem drops_empty {r : ℕ} {T : Variation B.M r} (hb : B.M.StableOverAlgebraics) (h : T.ArithmeticSpecials)
    (Y : Subvariety B.X) {k : ℤ} (hk : 0 < k) : OwnEnvelope.drops hb T Y k = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨_,_,hx⟩
  rw [OwnEnvelope.excess_of_arithmetic_specials hb T h] at hx
  have hn : 0 ≤ sdim (hb.envelope (point x)) := Int.natCast_nonneg _
  omega

end
end ZilberPink.Coordinates.SpinSweep
