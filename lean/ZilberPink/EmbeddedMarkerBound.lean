import ZilberPink.EmbeddedPointBound
import ZilberPink.AffineMarkerSum
import ZilberPink.AffineMarkerTransfer

/-!
# Embedded weight-one point bounds imply the point test for all weight-one systems
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open AffinePrincipal AffinePrincipal.Markers

/-- No immersion, level, group or rank assumption. -/
def WeightOnePointBound : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0) (W : WeightedVariation (obj p hp).M 1),
    W.V.OpenPointBound

theorem EmbeddedPointBound.weightOne (h : EmbeddedPointBound) : WeightOnePointBound := by
  intro d p hp W
  apply openPointBound_of_markers
  let K := WeightedVariation.pullback (regular p hp) W
  let z : (base p hp).X := Classical.choice inferInstance
  obtain ⟨_,F,hf⟩ := exists_identity_factor p hp K z
  have hb := h d (cut p) (cut_ne p hp) (enlarged p hp K) z F hf
  exact openPointBound_of_sum (W := K) (L := family p hp K) (List.mem_cons_self) hb

theorem WeightOnePointBound.embedded (h : WeightOnePointBound) : EmbeddedPointBound :=
  fun d p hp W _ _ _ => h d p hp W

theorem embeddedPointBound_iff_weightOne : EmbeddedPointBound ↔ WeightOnePointBound :=
  ⟨EmbeddedPointBound.weightOne,WeightOnePointBound.embedded⟩
end
end ZilberPink.Coordinates
