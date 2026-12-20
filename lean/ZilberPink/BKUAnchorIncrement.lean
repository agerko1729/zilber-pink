import ZilberPink.BKUAnchorIncrementMark
import ZilberPink.SPModelObj
import ZilberPink.MTListSum

/-!
# Orbit increments from a local condition on a joint kernel

The subvariety may be singular at the center. The kernel condition
only needs to hold at nearby points of maximal joint orbit rank
whose marked group contains the point group at the center.
-/

namespace ZilberPink.Coordinates

open Set HodgeSum

namespace Variation

variable {B : ModelObj} {r s : ℕ} (U : Variation B.M r) (V : Variation B.M s)
  (hw : U.weight = V.weight) {E : Subvariety B.X} {z : B.X}

theorem increment_le_of_near_max_kernel (hz : z ∈ (E : Set B.X))
    (hn : B.M.Near z (fun q => q ∈ (E : Set B.X) →
      (U.directSum V hw).pointOrbitRank q = (U.directSum V hw).data.a E →
      (U.directSum V hw).markedGroup z z ⊆ (U.directSum V hw).markedGroup z q →
      ∀ hq : q ∈ (U.directSum V hw).patch z, ∀ T ∈ (U.directSum V hw).chartLieSpace hq,
        (projRight r s).l T = 0 → (projLeft r s).l T ∈ lieSpace (rational_normalizer
          (GradingLie.rational_lie (U.markedGroup_rational (U.covers z)))))) :
    U.data.a E - U.pointOrbitRank z ≤ V.data.a E - V.pointOrbitRank z := by
  obtain ⟨q, hqE, hq, h, hm, hsub, _, hl, hr⟩ :=
    U.exists_generic_kernel_mark V hw B.smooth hz hn
  exact U.increment_le_of_kernel V hw hq hsub hl.ge hr.le (h hqE hm hsub hq)

theorem increment_le_of_near_kernel (hz : z ∈ (E : Set B.X))
    (hn : B.M.Near z (fun q => q ∈ (E : Set B.X) →
      ∀ hq : q ∈ (U.directSum V hw).patch z, ∀ T ∈ (U.directSum V hw).chartLieSpace hq,
        (projRight r s).l T = 0 → (projLeft r s).l T ∈ lieSpace (rational_normalizer
          (GradingLie.rational_lie (U.markedGroup_rational (U.covers z)))))) :
    U.data.a E - U.pointOrbitRank z ≤ V.data.a E - V.pointOrbitRank z :=
  U.increment_le_of_near_max_kernel V hw hz (hn.mono fun _ h hq _ _ => h hq)

end Variation

namespace WeightedVariation

variable {B : ModelObj} {w : ℤ} (U V : WeightedVariation B.M w)
  {E : Subvariety B.X} {z : B.X}

theorem increment_le_of_near_kernel (hz : z ∈ (E : Set B.X))
    (hn : B.M.Near z (fun q => q ∈ (E : Set B.X) →
      ∀ hq : q ∈ (U.plus V).V.patch z, ∀ T ∈ (U.plus V).V.chartLieSpace hq,
        (projRight U.r V.r).l T = 0 → (projLeft U.r V.r).l T ∈ lieSpace (rational_normalizer
          (GradingLie.rational_lie (U.V.markedGroup_rational (U.V.covers z)))))) :
    U.V.data.a E - U.V.pointOrbitRank z ≤ V.V.data.a E - V.V.pointOrbitRank z :=
  U.V.increment_le_of_near_kernel V.V (U.weight.trans V.weight.symm) hz hn

end WeightedVariation
end ZilberPink.Coordinates
