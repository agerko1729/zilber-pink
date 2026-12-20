import ZilberPink.PairDropField
import ZilberPink.GenericFibers
import ZilberPink.PeriodRationalGeneric
import ZilberPink.VeryGeneralGroup
import ZilberPink.ArcResolutionDone

/-!
# Arithmeticity of special subvarieties from point orbit ranks

On each irreducible subvariety one point simultaneously realizes its
arithmetic envelope and its maximal orbit rank. Consequently it suffices
to test preservation of orbit rank on envelopes of individual points.
For finite sums the same test on pairs suffices, including repeated pairs.
-/

namespace ZilberPink.Coordinates

open Set WeightedVariation
noncomputable section

variable {B : ModelObj} {r : ℕ} {w : ℤ}

namespace Variation

theorem exists_point_envelope_max (V : Variation B.M r) (hb : B.M.StableOverAlgebraics)
    (Y : Subvariety B.X) :
    ∃ x ∈ (Y : Set B.X), hb.envelope (ZilberPink.point x) = hb.envelope Y ∧
      V.pointOrbitRank x = V.data.a Y := by
  letI := B.M.locallyCompactSpace_points
  obtain ⟨C,hc,hp,hm⟩ := V.very_general_group (V.closedTransported B.smooth) Y
  obtain ⟨x,hx,hn⟩ := B.M.exists_avoiding_countable Y
    ((B.M.arithmeticExceptional_countable (Y : Set B.X)).union hc) (by
      rintro D (h | h)
      · exact ⟨B.M.isClosed_of_described h.1,h.2⟩
      exact hp D h)
  have he := B.M.arithmeticClosure_singleton_eq hx (by
    rintro ⟨D,hD,hx⟩
    exact hn ⟨D,Or.inl hD,hx⟩)
  have hg : V.dimPointLie x = V.data.g Y := (hm x hx).mpr (by
    rintro ⟨D,hD,hx⟩
    exact hn ⟨D,Or.inr hD,hx⟩)
  exact ⟨x,hx,SetLike.coe_injective he,V.orbit_of_max_group_smooth B.smooth hx hg⟩

theorem arithmeticSpecials_iff_point_envelope {V : Variation B.M r} (hb : B.M.StableOverAlgebraics) :
    V.ArithmeticSpecials ↔ ∀ x, V.pointOrbitRank x = V.data.a (hb.envelope (ZilberPink.point x)) := by
  rw [arithmeticSpecials_iff_envelope hb]
  constructor
  · intro h x
    rw [h,V.domain_point]
  intro h Y
  obtain ⟨x,_,he,hm⟩ := V.exists_point_envelope_max hb Y
  rw [←he,←h x,hm]

end Variation

theorem PairDrop.arithmetic_iff_point_envelope (hb : B.M.StableOverAlgebraics)
    (L : List (WeightedVariation B.M w)) :
    (sum L).V.ArithmeticSpecials ↔ ∀ U ∈ L, ∀ V ∈ L, ∀ x,
      (U.plus V).V.pointOrbitRank x = (U.plus V).V.data.a (hb.envelope (ZilberPink.point x)) := by
  rw [PairDrop.arithmetic_iff hb L]
  simp only [Variation.arithmeticSpecials_iff_point_envelope hb]

end
end ZilberPink.Coordinates
