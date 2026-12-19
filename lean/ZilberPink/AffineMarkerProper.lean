import ZilberPink.AffineMarkerValues
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Properness of simultaneous translated modular coordinates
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

open Metric

theorem norm_le (v : region (cut p)) : ‖v.val‖ ≤ 5 + ‖values p v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have h := norm_sq_le_jInvariant (v.val i)
  have he : values p v (some (i,0)) = jInvariant (v.val i) := by simp [values,marker_some,Translates.shift]
  have hn := norm_le_pi_norm (values p v) (some (i,0))
  rw [he] at hn
  nlinarith only [h,hn,sq_nonneg (‖v.val i‖-1),norm_nonneg (v.val i)]

theorem proper_values : IsProperMap (values p) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_values p,?_⟩
  intro K hK
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  let S := graph p ∩ Prod.snd ⁻¹' K
  have hc : IsCompact S := by
    refine ((isCompact_closedBall (0 : Vec d) (5+R)).prod hK).of_isClosed_subset
      ((closed_graph p).inter (hK.isClosed.preimage continuous_snd)) ?_
    rintro ⟨v,w⟩ ⟨hg,hw⟩
    obtain ⟨hv,he⟩ := (graph_iff p v w).mp hg
    refine ⟨?_,hw⟩
    rw [mem_closedBall,dist_zero_right]
    have h := norm_le p ⟨v,hv⟩
    rw [he] at h
    exact h.trans (add_le_add_right (hR w hw) _)
  rw [Subtype.isCompact_iff]
  have he : Subtype.val '' (values p ⁻¹' K) = Prod.fst '' S := by
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨(u.val,values p u),⟨(graph_iff p _ _).mpr ⟨u.property,rfl⟩,hu⟩,rfl⟩
    rintro ⟨⟨w,t⟩,⟨hg,ht⟩,rfl⟩
    obtain ⟨hw,he⟩ := (graph_iff p w t).mp hg
    exact ⟨⟨w,hw⟩,show values p ⟨w,hw⟩ ∈ K from he.symm ▸ (show t ∈ K from ht),rfl⟩
  rw [he]
  exact hc.image continuous_fst

end Markers

end AffinePrincipal
end
end ZilberPink.Coordinates
