import Mathlib.Topology.Connected.Clopen
import ZilberPink.LocalRealExp
import ZilberPink.RealGroupOrbit

/-!
# The identity component of the real group

Small real group elements are reached by real exponential paths.
Translation makes the identity path component relatively clopen,
so it is exactly the connected component of the identity.
-/

namespace ZilberPink.Coordinates

open Set Filter
open scoped Topology

theorem connectedComponentIn_eq_of_pathConnected_clopen {X : Type*} [TopologicalSpace X]
    {S T : Set X} {x : X} (hx : x ∈ S) (hst : S ⊆ T) (hc : IsPathConnected S)
    (ho : IsClopen (Subtype.val ⁻¹' S : Set T)) :
    connectedComponentIn T x = S := by
  refine Subset.antisymm ?_ (hc.isConnected.isPreconnected.subset_connectedComponentIn hx hst)
  rw [connectedComponentIn_eq_image (hst hx)]
  rintro _ ⟨y, hy, rfl⟩
  exact ho.connectedComponent_subset (show (⟨x, hst hx⟩ : T) ∈ Subtype.val ⁻¹' S from hx) hy

variable {r : ℕ} {G : Set (Mat r)}

def realPoints (G : Set (Mat r)) : Set (Mat r) :=
  {T | T ∈ G ∧ T.map (starRingEnd ℂ) = T}

namespace RationalGroup

variable (hG : RationalGroup G)
include hG

theorem isPathConnected_realIdentityGroup : IsPathConnected (realIdentityGroup G) :=
  isPathConnected_pathComponentIn (JoinedIn.target_mem hG.one_mem_realIdentityGroup)

theorem isClopen_realIdentityGroup :
    IsClopen (Subtype.val ⁻¹' realIdentityGroup G : Set (realPoints G)) := by
  have h (T : realPoints G) : ∀ᶠ U in 𝓝 T,
      U.val ∈ realIdentityGroup G ↔ T.val ∈ realIdentityGroup G := by
    have hu := isUnit_iff_ne_zero.mpr (hG.det_ne T.property.1)
    have hi : T.val⁻¹.map (starRingEnd ℂ) = T.val⁻¹ := by
      symm
      apply Matrix.inv_eq_right_inv
      conv_lhs => lhs; rw [← T.property.2]
      rw [← Matrix.map_mul, T.val.mul_nonsing_inv hu, Matrix.map_one _ (map_zero _) (map_one _)]
    let f := fun U : realPoints G => T.val⁻¹ * U.val
    have hf : Continuous f := continuous_const.mul continuous_subtype_val
    have h₀ : f T = 1 := T.val.nonsing_inv_mul hu
    have ht : Tendsto f (𝓝 T) (𝓝 1) := h₀ ▸ hf.tendsto T
    filter_upwards [ht.eventually hG.eventually_mem_realIdentityGroup] with U hU
    have hm : f U ∈ realIdentityGroup G := by
      apply hU (hG.mul_mem _ (hG.inv_mem T.property.1) _ U.property.1)
      rw [show f U = T.val⁻¹ * U.val from rfl, Matrix.map_mul, hi, U.property.2]
    have he : T.val * f U = U.val := T.val.mul_nonsing_inv_cancel_left _ hu
    constructor
    · intro hx
      have hh := hG.mul_mem_realIdentityGroup hx (hG.inv_mem_realIdentityGroup hm)
      rwa [← he, mul_assoc, (f U).mul_nonsing_inv
        (isUnit_iff_ne_zero.mpr (hG.det_ne (realIdentityGroup_subset hm))), mul_one] at hh
    · intro hx
      exact he ▸ hG.mul_mem_realIdentityGroup hx hm
  constructor
  · exact isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun T hT => (h T).mono fun _ he hm => hT (he.mp hm))
  · exact isOpen_iff_mem_nhds.mpr fun T hT => (h T).mono fun _ he => he.mpr hT

theorem connectedComponentIn_realPoints :
    connectedComponentIn (realPoints G) 1 = realIdentityGroup G :=
  connectedComponentIn_eq_of_pathConnected_clopen hG.one_mem_realIdentityGroup
    (fun _ h => JoinedIn.target_mem h) hG.isPathConnected_realIdentityGroup hG.isClopen_realIdentityGroup

end RationalGroup
end ZilberPink.Coordinates
