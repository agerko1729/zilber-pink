import ZilberPink.Adjoint
import ZilberPink.ProjectionTrace
import ZilberPink.Atlas

/-!
# A fixed group's orbit dimension is constant

Fix a rational group containing the point tori throughout a connected
parameter set. Its Lie algebra is invariant under the negative-weight
projector. The projector varies continuously if the torus operators
do, even if the splitting columns are discontinuous.
-/

namespace ZilberPink.Coordinates

open Module Set

variable {r : ℕ} {E : Type*} [TopologicalSpace E] {U : Set E}
  {w : ℤ} {a : Fin r → ℤ} {H : E → Mat r} {S : Set (Mat r)}

theorem orbit_constant (hc : IsPreconnected U) (ht : ContinuousTorus w a H U)
    (hb : ∀ x ∈ U, (H x).det ≠ 0) (hS : RationalGroup S)
    (hT : ∀ x ∈ U, hodgeTorus w a (H x) ⊆ S) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    Filtered.rank (parabolicSpace a (H x)) (lieSpace hS) =
      Filtered.rank (parabolicSpace a (H y)) (lieSpace hS) := by
  obtain ⟨W⟩ := exists_weights a
  have h := rank_constant_of_projection (lieSpace hS) (fun t => negative w (H t) W) hc
    (fun t htu T => negative_idempotent w (H t) W (isUnit_iff_ne_zero.mpr (hb t htu)) T)
    (fun t htu _ hm => negative_mem W (hb t htu) hS (hT t htu) hm)
    (negative_continuous W ht) hx hy
  simpa only [negative_ker W (hb x hx), negative_ker W (hb y hy)] using h

theorem lieSpace_mono {S T : Set (Mat r)} (hS : RationalGroup S) (hT : RationalGroup T)
    (h : S ⊆ T) : lieSpace hS ≤ lieSpace hT := by
  rintro v ⟨f, h0, hm, ha⟩
  exact ⟨f, h0, hm.mono (fun _ hv => h hv), ha⟩

namespace Variation

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) {i x : X}

/-- Lie algebra of a point group in the indicated chart. -/
def chartLieSpace (hi : x ∈ V.patch i) : Submodule ℂ (Mat r) :=
  lieSpace (rational_pointGroup V.weight V.label (V.H i x) (V.polarized i x hi).basis)

theorem chart_finrank (hi : x ∈ V.patch i) :
    finrank ℂ (V.pointLieSpace x) = finrank ℂ (V.chartLieSpace hi) := by
  unfold pointLieSpace chartLieSpace
  rw [← groupRank_eq_finrank, ← groupRank_eq_finrank]
  apply congrArg (maxRank r)
  funext k
  exact propext (V.chart_group_test hi (V.covers x) k)

theorem chart_orbitRank (hi : x ∈ V.patch i) :
    V.pointOrbitRank x = Filtered.rank (parabolicSpace V.label (V.H i x)) (V.chartLieSpace hi) := by
  unfold pointOrbitRank pointLieSpace chartLieSpace
  rw [← orbitRank_eq_filtered, ← orbitRank_eq_filtered]
  apply congrArg (fun p => (maxRank r p : ℤ))
  funext k
  exact propext (V.chart_domain_test hi (V.covers x) k)

end Variation
end ZilberPink.Coordinates
