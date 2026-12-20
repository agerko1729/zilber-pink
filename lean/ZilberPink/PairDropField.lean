import ZilberPink.PairDropList
import ZilberPink.ArithmeticGainFinite
import ZilberPink.ArithmeticSpreadDimension
import ZilberPink.MTPullbackRanks

/-!
# Fields of definition from pairs

On a stable base all special subvarieties of a system
are arithmetic precisely when passing to the arithmetic
envelope never increases its orbit rank. For a sum this
needs to be checked only on pairs.
-/

namespace ZilberPink.Coordinates

open Set WeightedVariation
noncomputable section
variable {A B : ModelObj} {r s : ℕ} {w : ℤ}

namespace Variation

variable {V : Variation B.M r} {U : Variation B.M s}

theorem arithmeticSpecials_iff_envelope (hb : B.M.StableOverAlgebraics) :
    V.ArithmeticSpecials ↔ ∀ Y, V.data.a (hb.envelope Y) = V.data.a Y := by
  refine ⟨fun h => h.domain_envelope hb, fun h Y hY => (hb.envelope_eq_iff Y).mp ?_⟩
  have hl := hb.le_envelope Y
  have hg := (V.domain_eq_iff_group_eq_smooth B.smooth hl).mp (h Y).symm
  exact (hl.eq_or_lt.resolve_right fun hn => hY _ hn hg.symm).symm

theorem ArithmeticSpecials.representation (h : V.ArithmeticSpecials) (hq : V.LocalHodgeRepresentation U) :
    U.ArithmeticSpecials := by
  intro Y hY
  apply h Y
  intro Z hlt he
  have hv := V.domain_eq_smooth B.smooth hlt.le he.symm
  have hm := U.domain_mono hlt.le
  have hi := hq.increment B.smooth hlt.le
  exact hY Z hlt ((U.domain_eq_iff_group_eq_smooth B.smooth hlt.le).mp (by omega)).symm

theorem ArithmeticSpecials.pullback {f : A.X → B.X} (h : V.ArithmeticSpecials) (hf : A.M.RegularInCharts B.M f)
    (ha : A.M.StableOverAlgebraics) (hb : B.M.StableOverAlgebraics)
    (he : ∀ σ x, f (ha.act σ x) = hb.act σ (f x)) : (V.pullback hf).ArithmeticSpecials := by
  apply (arithmeticSpecials_iff_envelope ha).mpr
  intro Z
  rw [(V.pullback_ranks hf B.smooth _).2,(V.pullback_ranks hf B.smooth _).2,hf.imageClosure_envelope ha hb he]
  exact h.domain_envelope hb _

end Variation

namespace PairDrop

theorem arithmetic_iff (hb : B.M.StableOverAlgebraics) (L : List (WeightedVariation B.M w)) :
    (sum L).V.ArithmeticSpecials ↔ ∀ U ∈ L, ∀ V ∈ L, (U.plus V).V.ArithmeticSpecials := by
  constructor
  · exact fun h _ hu _ hv => h.representation (pair_representation L hu hv)
  intro h
  apply (Variation.arithmeticSpecials_iff_envelope hb).mpr
  intro Z
  symm
  apply (eq_iff L (hb.le_envelope Z)).mpr
  exact fun U hu V hv => ((h U hu V hv).domain_envelope hb Z).symm

end PairDrop
end
end ZilberPink.Coordinates
