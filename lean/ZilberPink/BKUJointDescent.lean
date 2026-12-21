import ZilberPink.BKUJointStationary
import ZilberPink.BKUReturnSpecials

/-!
# Descent in the presence of both small and large Hodge domains
-/

namespace ZilberPink.Coordinates.JointCentralizer

open Function Set Filter
open scoped Topology
noncomputable section

open WeightedVariation Classical
variable {B : ModelObj} {w : ℤ} (hb : B.M.StableOverAlgebraics) (Y : Subvariety B.X)
local notation "W" => WeightedVariation B.M w

variable (L K : List (WeightedVariation B.M w))

theorem gain_bound_arithmetic (hk : (sum K).V.ArithmeticSpecials (B:=B)) :
    gain hb Y L ≤ (L.map fun U => if U ∈ K then 0 else remainder hb Y U).sum := by
  have h : gain hb Y K = 0 := sub_eq_zero.mpr (hk.domain_envelope hb Y)
  simpa only [h,zero_add] using gain_bound hb Y L K

theorem defined_optimum_of_bound {A : Set B.X} (ha : Chow.DefinedOverAlgebraics B.M.chow A)
    (hy : Y ∈ optima (sum L).V.data.e (inside A)) (hk : (sum K).V.ArithmeticSpecials (B:=B))
    (h : (L.map fun U => if U ∈ K then 0 else remainder hb Y U).sum ≤
      max 1 (sdim (hb.envelope Y) - sdim Y)) :
    Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) := by
  by_contra hn
  obtain ⟨hu,hv⟩ := gain_large hb Y L ha hy hn
  rw [←gain_remaining] at hv
  have ht := gain_bound_arithmetic hb Y L K hk
  omega

variable (h : ∀ U ∈ L, RankOneProducts.Origin hb U ∨
    U.V.data.a (hb.envelope Y) ≤ U.V.restrictedMonodromyRank Y ∨
    RetainsMotion hb Y U ∧ 0 < U.V.data.p Y)

include h in
/-- Large summands may be present. Each one must retain enough monodromy
on Y unless it is already among the permitted pullbacks. -/
theorem gain_zero_mixed : gain hb Y L = 0 := by
  rw [gain_remaining]
  have ha : ∀ U ∈ remaining hb Y L, RankOneProducts.Origin hb U := by
    intro U hU
    obtain ⟨hu,hr⟩ := (mem_remaining hb Y L U).mp hU
    rcases h U hu with he | he | ⟨hm,hp⟩
    · exact he
    · exact (hr.not_ge (sub_nonpos.mpr he)).elim
    exact (hp.ne' (period_zero_of_remaining hb Y hm hr)).elim
  exact sub_eq_zero.mpr ((RankOneProducts.origin_specials hb _ ha).domain_envelope hb Y)

include h in
theorem defined_special_mixed {r : ℕ} {V : Variation B.M r} (hv : (sum L).V.LocalHodgeRepresentation V)
    (hy : Y ∈ V.pathSpecial) : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) := by
  apply (V.pathSpecial_defined_iff_envelope hb hy).mpr
  apply sub_eq_zero.mp
  exact ((hv.gain_le_of_representation hb Y).trans_eq (gain_zero_mixed hb Y L h)).antisymm
    (V.envelopeGain_nonneg hb Y)

end
end ZilberPink.Coordinates.JointCentralizer
