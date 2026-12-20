import ZilberPink.BKUAnchorGain

/-!
# Failure of contraction for source defect at general points
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

/-- On every positive-dimensional input, the inequality for orbit
loss fails if orbit dimension is replaced throughout by source defect. -/
theorem exists_defect_noncontraction (hb : B.M.StableOverAlgebraics) (Y : Subvariety B.X) (hd : 0 < sdim Y) :
    ∃ x ∈ (Y : Set B.X), hb.envelope (ZilberPink.point x) = hb.envelope Y ∧
      V.data.e Y - V.data.e (ZilberPink.point x) <
        V.data.e (hb.envelope Y) - V.data.e (hb.envelope (ZilberPink.point x)) := by
  obtain ⟨x,hx,he,ha⟩ := V.exists_point_envelope_max hb Y
  refine ⟨x,hx,he,?_⟩
  rw [he,sub_self,V.source_defect_point,V.source_defect_sdim,ha]
  omega
end Variation

end
end ZilberPink.Coordinates
