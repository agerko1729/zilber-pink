import ZilberPink.BKUBalanceFiber
import ZilberPink.BKUResidualSmallPairs

/-!
# Loss at every enlargement of a residual point with no greater defect

An arithmetic represented system retains its orbit dimension on
the arithmetic envelope of the enlargement. Extending further
along period fibers bounds the remaining loss from below.
-/

namespace ZilberPink.Coordinates

open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {r s : ℕ} {V : Variation B.M r} {U : Variation B.M s}
    {x : B.X} {Y Z : Subvariety B.X}

namespace Variation.LocalHodgeRepresentation

theorem residual_enlargement_loss (h : V.LocalHodgeRepresentation U)
    (hb : B.M.StableOverAlgebraics) (hu : U.ArithmeticSpecials (B:=B))
    (hx : x ∈ V.residualDrops hb Y) (hz : x ∈ (Z : Set B.X)) (hle : Z ≤ Y)
    (hd : V.data.e Z ≤ V.pointOrbitRank x) :
    1 ≤ sdim (hb.envelope Z) - sdim Z ∧
      U.orbitExtensionBound hb Z Y - sdim Z + (V.data.a Y - V.pointOrbitRank x - sdim (hb.envelope Y)) ≤
        V.relativeOrbitRank (B:=B) U Y - V.relativeOrbitRank (B:=B) U Z := by
  have hl : hb.envelope (ZilberPink.point x) ≤ hb.envelope Z :=
    hb.envelope_le (hb.envelope_defined Z) (singleton_subset_iff.mpr (hb.le_envelope Z hz))
  obtain ⟨T,hT,hTY,_,he,hbnd⟩ := hu.exists_arithmetic_orbit_extension hb hle
  constructor
  · have hlt : Z < hb.envelope Z := by
      refine lt_of_le_of_ne (hb.le_envelope Z) fun heq => ?_
      have hi := hx.2.2 (hb.envelope Z) hl (hT.trans hTY)
      have hs := hx.2.1
      have hy := V.domain_mono (hb.le_envelope Y)
      rw [← heq,source_defect_sdim] at hi
      omega
    have hs := sdim_strictMono B.smooth.1 hlt
    omega
  have hi := hx.2.2 T (hl.trans hT) hTY
  have hr := h.increment B.smooth hTY
  rw [he,hu.domain_envelope hb Y] at hr
  simp only [source_defect_sdim] at hi hd
  unfold relativeOrbitRank
  omega

end Variation.LocalHodgeRepresentation

namespace PairLoss

open Classical
variable {w : ℤ} (hb : B.M.StableOverAlgebraics) (L K : List (WeightedVariation B.M w))
    (hk : K ⊆ L) (ha : (sum K).V.ArithmeticSpecials (B:=B))

include hk ha in
theorem residual_enlargement_pairs (hx : x ∈ (sum L).V.residualDrops hb Y)
    (hz : x ∈ (Z : Set B.X)) (hle : Z ≤ Y) (hd : (sum L).V.data.e Z ≤ (sum L).V.pointOrbitRank x) :
    1 ≤ sdim (hb.envelope Z) - sdim Z ∧
      (sum K).V.orbitExtensionBound hb Z Y - sdim Z +
        ((sum L).V.data.a Y - (sum L).V.pointOrbitRank x - sdim (hb.envelope Y)) ≤
        loss (sum L) Z Y - loss (sum K) Z Y ∧
      loss (sum L) Z Y - loss (sum K) Z Y ≤
        ∑ U ∈ L.toFinset \ K.toFinset, ∑ T ∈ L.toFinset, directed U T Z Y := by
  have h : (sum L).V.LocalHodgeRepresentation (sum K).V :=
    representation_sum K fun _ h => (quotient_of_mem (hk h)).representation
  obtain ⟨he,hh⟩ := h.residual_enlargement_loss hb ha hx hz hle hd
  unfold Variation.relativeOrbitRank at hh
  exact ⟨he,by unfold loss; omega,relative_le_pairs L K hk hle⟩

include hk ha in
/-- The excess adds to the positive dimension increase on taking
the arithmetic envelope, so at least two units of loss remain. -/
theorem residual_two (hx : x ∈ (sum L).V.residualDrops hb Y)
    (hz : x ∈ (Z : Set B.X)) (hle : Z ≤ Y) (hd : (sum L).V.data.e Z ≤ (sum L).V.pointOrbitRank x) :
    2 ≤ loss (sum L) Z Y - loss (sum K) Z Y := by
  obtain ⟨he,hh,_⟩ := residual_enlargement_pairs hb L K hk ha hx hz hle hd
  have ht := hx.2.1
  unfold Variation.orbitExtensionBound at hh
  omega

end PairLoss
end
end ZilberPink.Coordinates
