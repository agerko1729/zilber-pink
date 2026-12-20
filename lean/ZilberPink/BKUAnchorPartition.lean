import ZilberPink.BKUAnchorResidual
import ZilberPink.BKUAnchorArithmeticBound

/-!
# Partitioning a large rank loss by arithmetic defect drops
-/

namespace ZilberPink.Coordinates.PairProjector

open Function Set Filter
open scoped Topology
noncomputable section

open WeightedVariation IrreducibleFactors
variable {B : ModelObj} {w : ℤ}

variable (hb : B.M.StableOverAlgebraics) (L : List (WeightedVariation B.M w)) (Y : Subvariety B.X)

/-- Although the residual test allows complex competitors between
the envelopes, it suffices to exclude arithmetic competitors. -/
theorem residual_eq_diff :
    (sum L).V.residualDrops hb Y =
      PointExcess.drops False (sum L).V Y (cutoff hb Y) \ fromArithmetic hb L Y := by
  let V := (sum L).V
  ext x
  let E := hb.envelope (ZilberPink.point x)
  constructor
  · intro hx
    refine ⟨(V.residual_subset hb Y hx).1,?_⟩
    rintro ⟨_,Z,hZ,ha,hd,ht⟩
    exact hd.not_ge (hx.2.2 Z (hb.envelope_le ha (singleton_subset_iff.mpr ht)) hZ)
  rintro ⟨⟨hx,_,ht⟩,hn⟩
  unfold cutoff at ht
  rw [Variation.source_defect_sdim] at ht
  refine ⟨hx,by omega,fun Z hl hr => ?_⟩
  have he : V.data.a (hb.envelope E) = V.data.a E := by
    rw [(hb.envelope_eq_iff E).mpr (hb.envelope_defined _)]
  have h := V.domain_envelope_of_le hb hl he
  have hs := (sdim_strictMono B.smooth.1).monotone (hb.le_envelope Z)
  have hd : V.data.e (hb.envelope Z) ≤ V.data.e Z := by
    simp only [Variation.source_defect_sdim,h]
    omega
  by_contra! hp
  exact hn ⟨hx,hb.envelope Z,hb.envelope_le (hb.envelope_defined Y) hr,
    hb.envelope_defined Z,hd.trans_lt hp,hb.le_envelope Z (hl (hb.le_envelope _ (mem_singleton x)))⟩

/-- Finiteness is used only among arithmetic competitors on this
one envelope. The conclusion covers all large losses on Y. -/
theorem bound_iff_residual
    (hf : (optima (sum L).V.data.e (CMSweep.arithmeticInside B (hb.envelope Y))).Finite) :
    Bound (B:=B) L Y (PointExcess.drops False (sum L).V Y (cutoff hb Y)) ↔
      Bound (B:=B) L Y ((sum L).V.residualDrops hb Y) := by
  rw [residual_eq_diff]
  refine ⟨fun h => h.subset diff_subset,fun h => (h.union (bound_fromArithmetic hb L Y hf)).subset ?_⟩
  intro x hx
  by_cases ht : x ∈ fromArithmetic hb L Y
  · exact Or.inr ht
  exact Or.inl ⟨hx,ht⟩

end
end ZilberPink.Coordinates.PairProjector
