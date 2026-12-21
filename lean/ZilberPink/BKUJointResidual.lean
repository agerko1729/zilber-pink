import ZilberPink.BKUJointDescent
import ZilberPink.BKUResidualSmallEstimate

/-!
# Both members of a detecting pair can be chosen after accounting for monodromy
-/

namespace ZilberPink.Coordinates.JointCentralizer

open Function Set Filter
open scoped Topology
noncomputable section

open WeightedVariation PairProjector PairLoss Classical
variable {B : ModelObj} {w : ℤ} (hb : B.M.StableOverAlgebraics)
    (L : List (WeightedVariation B.M w)) (hp : ∀ U ∈ L, 0 < U.V.data.p (whole B.X))
    {Y Z : Subvariety B.X} {x : B.X}

theorem residual_gain (hx : x ∈ (sum L).V.residualDrops hb Y)
    (hz : x ∈ (Z : Set B.X)) (hle : Z ≤ Y) (hd : (sum L).V.data.e Z ≤ (sum L).V.pointOrbitRank x) :
    1 ≤ sdim (hb.envelope Z) - sdim Z ∧
      sdim (hb.envelope Z) - sdim Z + ((sum L).V.data.a Y - (sum L).V.pointOrbitRank x - sdim (hb.envelope Y))
        ≤ gain hb Z L - gain hb Y L := by
  have hl : hb.envelope (point x) ≤ hb.envelope Z :=
    hb.envelope_le (hb.envelope_defined Z) (singleton_subset_iff.mpr (hb.le_envelope Z hz))
  have hh := hx.2.2 _ hl (hb.envelope_le (hb.envelope_defined Y) (hle.trans (hb.le_envelope Y)))
  have hs := hx.2.1
  have hn := (sum L).V.domain_mono (hb.le_envelope Y)
  simp only [Variation.source_defect_sdim] at hh hd
  have ht : Z < hb.envelope Z := by
    refine lt_of_le_of_ne (hb.le_envelope Z) fun he => ?_
    rw [←he] at hh
    omega
  have ht' := sdim_strictMono B.smooth.1 ht
  unfold gain Variation.envelopeGain
  omega

include hp in
/-- First delete the terms accounted for by monodromy on Z.
Then subtract the joint loss of the remaining small terms. -/
theorem residual_remaining_loss (hx : x ∈ (sum L).V.residualDrops hb Y)
    (hz : x ∈ (Z : Set B.X)) (hle : Z ≤ Y) (hd : (sum L).V.data.e Z ≤ (sum L).V.pointOrbitRank x) :
    let K := remaining hb Z L
    2 ≤ gain hb Z L - gain hb Y L ∧ gain hb Z L - gain hb Y L ≤
      loss (sum K) Z Y - loss (sum (smallFactors (B:=B) K)) Z Y := by
  intro K
  obtain ⟨ht,hh⟩ := residual_gain hb L hx hz hle hd
  have hu := hx.2.1
  refine ⟨by omega,?_⟩
  have hk : K ⊆ L := fun _ h => ((mem_remaining hb Z L _).mp h).1
  have h₁ := (small_representation (B:=B) K).gain_difference_le hb
    (small_specials hb K fun U hU => hp U (hk hU)) hle
  have h₂ := gain_mono hb Y hk
  have he := gain_remaining hb Z L
  change gain hb Z L = gain hb Z K at he
  unfold gain at he h₂ ⊢
  unfold Variation.relativeOrbitRank at h₁
  unfold loss
  omega

end
end ZilberPink.Coordinates.JointCentralizer
