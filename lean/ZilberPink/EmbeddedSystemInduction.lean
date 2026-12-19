import ZilberPink.SmallerOrbitTests
import ZilberPink.EmbeddedMarkerBound
import ZilberPink.WeightLiftExact

/-!
# Closed period embeddings suffice in each dimension
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace SmallerOrbitTests

open AffinePrincipal AffinePrincipal.Markers

variable {n : ℕ} (h : SmallerOrbitTests n)

theorem affine_points (hb : ∀ E : EmbeddedSystem, E.d ≤ n → E.V.OpenPointBound)
    {d r : ℕ} (p : PrimeChart.Pol d) (hp : p ≠ 0) (hd : d ≤ n) (V : Variation (obj p hp).M r) :
    V.OpenPointBound := by
  have hk : V.weightOneRealization.V.OpenPointBound := by
    apply openPointBound_of_markers
    let K := WeightedVariation.pullback (regular p hp) V.weightOneRealization
    let z : (base p hp).X := Classical.choice inferInstance
    obtain ⟨_,F,hf⟩ := exists_identity_factor p hp K z
    let E : EmbeddedSystem := ⟨d,cut p,cut_ne p hp,enlarged p hp K,z,F,hf⟩
    exact openPointBound_of_sum (W := K) (L := family p hp K) List.mem_cons_self (hb E hd)
  obtain ⟨O,ho,hn,ha⟩ := hk
  refine ⟨O,ho,hn,fun x hx => ?_⟩
  have hh := ha x hx
  have he := V.weightOneRealization_orbit (point x)
  rw [Variation.domain_point,Variation.domain_point] at he
  rwa [he,V.weightOneRealization_orbit] at hh

include h

theorem step (hb : ∀ E : EmbeddedSystem, E.d ≤ n → E.V.OpenPointBound) :
    SmallerOrbitTests (n+1) := by
  intro B r V hd he
  obtain ⟨d,⟨G⟩⟩ := B.M.exists_coverProjection
  have hu : sdim (whole G.targetModel.X) ≤ n := by
    have hh : sdim (whole G.targetModel.X) = sdim (whole B.X) := G.project_dimension.trans G.source_dimension
    omega
  have hd' : d ≤ n := by
    have hx : sdim (whole G.targetModel.X) = d := dimension _ _
    omega
  apply G.bound_of_target V he
  intro k W _ hp
  exact W.openOrbitBound_of_point_slices (sliceCoord G.p G.ne_zero)
    (sliceCoord_regular _ _) (sliceCoord_separates _ _) hp (affine_points hb _ _ hd' W) (h.slices W hu)

end SmallerOrbitTests
end
end ZilberPink.Coordinates
