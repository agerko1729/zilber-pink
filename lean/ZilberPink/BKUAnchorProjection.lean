import ZilberPink.BKUAnchorGain
import ZilberPink.BKUFieldAllowance

/-!
# Orbit gain through an equivariant regular map
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

variable {A : ModelObj} (hb : B.M.StableOverAlgebraics) (ha : A.M.StableOverAlgebraics)
    {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    (he : ∀ σ t, f (ha.act σ t) = hb.act σ (f t))

include he in
theorem envelopeGain_pullback (Z : Subvariety A.X) :
    (V.pullback hf).envelopeGain ha Z = V.envelopeGain hb (hf.imageClosure Z) := by
  rw [envelopeGain,envelopeGain,(V.pullback_ranks hf B.smooth _).2,(V.pullback_ranks hf B.smooth _).2,
    hf.imageClosure_envelope ha hb he]

include he in
theorem envelopeGain_le_source {s : ℕ} {W : Variation A.M s}
    (h : W.LocalHodgeRepresentation (V.pullback hf)) {Z : Subvariety A.X} {Y : Subvariety B.X}
    (hle : hf.imageClosure Z ≤ Y) :
    V.envelopeGain hb Y ≤ W.envelopeGain ha Z := by
  apply (V.envelopeGain_antitone hb hle).trans
  rw [← V.envelopeGain_pullback hb ha hf he]
  have h' := h.increment A.smooth (ha.le_envelope Z)
  unfold envelopeGain
  omega
end Variation

end
end ZilberPink.Coordinates
