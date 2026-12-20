import ZilberPink.ScalarEnlarge
import ZilberPink.NeatMarkerOffsets
import ZilberPink.ConnectedEmbeddedBound

/-!
# Lifting the point test by a joint period embedding in the same dimension
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Legendre.NeatMarker

theorem ConnectedEmbeddedPoints.of_monodromy (h : ConnectedEmbeddedPoints) (A : ModelObj)
    (W : WeightedVariation A.M 1)
    (hm : ∀ x, W.V.monodromyGroup x ≤ W.V.connectedPrincipalGroup A.smooth x 4) : W.V.OpenPointBound := by
  obtain ⟨x,_,hx⟩ := (W.V.group_isGreatest (whole A.X)).1
  obtain ⟨F,hF⟩ := ScalarChart.exists_patch x
  let s (i : ScalarChart.Index A) := F.scalar x i.1
  obtain ⟨v,hv,ha,hg⟩ := exists_offsets W x s
  have hx' : x ∈ F.source v := ⟨hF,ha⟩
  letI := A.irreducible_openPart (F.open_source v) ⟨x,hx'⟩
  let z : (F.base v).X := ⟨x,hx'⟩
  obtain ⟨hk,G,hG⟩ := F.embedded v W hv z hg hx (hm x)
  have hb := h (F.base v) (WeightedVariation.sum (F.family v W)) z hk G hG
  apply (W.V.openPointBound_iff_pullback_of_dimension (F.regular v) (F.dense v) (F.dimension v)).mpr
  exact AffinePrincipal.Markers.openPointBound_of_sum (F.mem_family v W) hb

theorem ConnectedEmbeddedPoints.arbitrary (h : ConnectedEmbeddedPoints) (B : ModelObj)
    (W : WeightedVariation B.M 1) : W.V.OpenPointBound := by
  obtain ⟨P,C,f,hf,_,_,_,hd,he,hg⟩ := W.V.exists_finite_open_connectedLevel 4
  let hu := P.regular.comp hf
  apply (W.V.openPointBound_iff_pullback_of_dimension hu hd he).mpr
  exact h.of_monodromy C (WeightedVariation.pullback hu W) hg
end
end ZilberPink.Coordinates
