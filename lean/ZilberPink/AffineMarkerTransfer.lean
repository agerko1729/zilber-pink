import ZilberPink.AffineMarkerBase
import ZilberPink.MTListSingle
import ZilberPink.GOTransport

/-!
# Restriction to the marker open and direct sum preserve the point test
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal

open PrimeChart MvPolynomial
variable {d : ℕ} (p : Pol d)

namespace Markers

open Legendre

variable {p} {hp : p ≠ 0} {r : ℕ} (V : Variation (obj p hp).M r)

theorem openPointBound_of_markers (h : (V.pullback (regular p hp)).OpenPointBound) :
    V.OpenPointBound := by
  let hf := regular p hp
  obtain ⟨q,hq,hb⟩ := (pointBound_iff_polynomial (cut p) (cut_ne p hp) _).mp h
  refine (pointBound_iff_polynomial p hp V).mpr ⟨cut p * q,mul_ne_zero (cut_ne p hp) hq,fun x hx => ?_⟩
  rw [map_mul]
  by_cases h' : eval (back p x).val (cut p) = 0
  · rw [h',zero_mul]
  have hm : x ∈ range (incl p hp) := by rwa [range_incl]
  obtain ⟨y,rfl⟩ := hm
  have ha : (V.pullback hf).data.a (whole (base p hp).X) = V.data.a (whole (obj p hp).X) := by
    rw [(V.pullback_ranks hf (obj p hp).smooth _).2,hf.imageClosure_whole (dense p hp)]
  have hh : (V.pullback hf).pointOrbitRank y + d < (V.pullback hf).data.a (whole (base p hp).X) := by
    rwa [V.pullback_pointOrbitRank,ha]
  exact mul_eq_zero_of_right _ (hb y hh)

theorem openPointBound_of_sum {B : ModelObj} {w : ℤ} {W : WeightedVariation B.M w}
    {L : List (WeightedVariation B.M w)} (hw : W ∈ L) (hb : (WeightedVariation.sum L).V.OpenPointBound) :
    W.V.OpenPointBound := by
  letI := B.M.t1
  obtain ⟨U,hu,hn,h⟩ := hb
  refine ⟨U,hu,hn,fun x hx => ?_⟩
  have he := (WeightedVariation.quotient_of_mem hw).increment B.smooth (le_whole (ZilberPink.point x))
  rw [Variation.domain_point,Variation.domain_point] at he
  have hh := h x hx
  omega

end Markers

end AffinePrincipal
end
end ZilberPink.Coordinates
