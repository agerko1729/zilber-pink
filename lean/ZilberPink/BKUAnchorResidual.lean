import ZilberPink.BKUAnchorGain
import ZilberPink.IrredFactorsGain
import ZilberPink.BKUFieldAllowance

/-!
# Points where a large orbit drop has no defect drop between the envelopes
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

open IrreducibleFactors
variable (hb : B.M.StableOverAlgebraics) (Y : Subvariety B.X)

/-- Test only a large loss on the input with no strict defect drop
anywhere between the two arithmetic envelopes. -/
def residualDrops : Set B.X :=
  {x ∈ (Y : Set B.X) | V.pointOrbitRank x + sdim (hb.envelope Y) < V.data.a Y ∧
    ∀ Z, hb.envelope (ZilberPink.point x) ≤ Z → Z ≤ hb.envelope Y →
      V.data.e (hb.envelope Y) ≤ V.data.e Z}

variable {x : B.X}

theorem residual_gain (h : x ∈ V.residualDrops hb Y) :
    V.envelopeGain hb Y + sdim (hb.envelope (ZilberPink.point x)) < V.envelopeGain hb (ZilberPink.point x) := by
  have he := h.2.2 _ le_rfl (hb.envelope_le (hb.envelope_defined Y)
    (singleton_subset_iff.mpr (hb.le_envelope Y h.1)))
  have hl := h.2.1
  simp only [source_defect_sdim] at he
  unfold envelopeGain
  rw [V.domain_point]
  omega

theorem residual_subset : V.residualDrops hb Y ⊆ exceptional (B:=B) hb Y V := by
  intro x hx
  have h := V.residual_gain hb Y hx
  have hl := V.envelopeGain_nonneg hb Y
  have hd := hx.2.1
  unfold envelopeGain at h hl
  rw [V.domain_point] at h
  refine ⟨⟨hx.1,False.elim,?_⟩,?_⟩
  · unfold cutoff
    rw [source_defect_sdim]
    omega
  rw [OwnEnvelope.excess,source_defect_sdim]
  omega

theorem residual_not_lift (h : x ∈ V.residualDrops hb Y) :
    ¬ FieldProjector.LiftLinear hb V x (V.envelopeGain hb Y + sdim (hb.envelope (ZilberPink.point x))) := by
  intro hh
  have hg := V.residual_gain hb Y h
  have ht := hh.bound
  unfold envelopeGain at hg ht
  rw [V.domain_point] at hg
  omega

theorem residual_not_defined (h : x ∈ V.residualDrops hb Y) : ¬ Chow.DefinedOverAlgebraics B.M.chow {x} := by
  intro he
  have ht := (V.residual_subset hb Y h).2
  rw [OwnEnvelope.excess_of_defined hb V he] at ht
  omega
end Variation

end
end ZilberPink.Coordinates
