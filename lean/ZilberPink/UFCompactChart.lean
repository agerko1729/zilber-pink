import ZilberPink.ComplexTopology
import ZilberPink.AffinePiece

/-!
# Compact classical neighborhoods on a subvariety

On a small closed ball the affine prime locus recovers points of
the subvariety. The inverse coordinate map on this compact set
is continuous, including at singular points.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    {Y : Subvariety X} {x : X}

theorem exists_compact_inter (hx : x ∈ (Y : Set X)) {U : Set M.Points} (hu : U ∈ 𝓝 (M.point x)) :
    ∃ W ∈ 𝓝 (M.point x), W ⊆ U ∧ IsCompact (W ∩ M.value ⁻¹' (Y : Set X)) := by
  obtain ⟨j, hj, V, hV, hv⟩ := (M.eventually_point_iff x (· ∈ U)).mp hu
  have hY : ∃ x ∈ (Y : Set X), M.rep x j ≠ 0 := ⟨x, hx, hj⟩
  let A := PrimeChart.locus (M.chartPrime j Y hY)
  have hA : IsClosed A := by
    simp only [A, PrimeChart.locus, setOf_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_eq (MvPolynomial.continuous_eval p) continuous_const
  obtain ⟨K, hk, hs, hK⟩ := LocallyCompactSpace.local_compact_nhds _ _
    (inter_mem hV (M.eventually_affinePiece j Y hY hj))
  let W := {u : M.Points | M.rep (M.value u) j ≠ 0 ∧ M.chart j (M.value u) ∈ K}
  have hw : W ∈ 𝓝 (M.point x) :=
    (M.eventually_point_iff x (· ∈ W)).mpr ⟨j, hj, K, hk, fun _ h₁ h₂ => ⟨h₁, h₂⟩⟩
  refine ⟨W, hw, fun u h => hv (M.value u) h.1 (hs h.2).1, ?_⟩
  let T := K ∩ A
  letI : CompactSpace T := isCompact_iff_compactSpace.mp (hK.inter_right hA)
  have hr (t : T) : ∃ y ∈ (Y : Set X), M.rep y j ≠ 0 ∧ M.chart j y = t.val :=
    (hs t.property.1).2 t.property.2
  choose g hg hgj he using hr
  have hc : Continuous (M.point ∘ g) := by
    apply continuous_iff_continuousAt.mpr
    intro t U hU
    obtain ⟨V, hV, hsub⟩ := ((M.eventually_point_iff (g t) (· ∈ U)).mp hU).in_chart (hgj t)
    rw [he t] at hV
    change ∀ᶠ z in 𝓝 t, M.point (g z) ∈ U
    filter_upwards [(continuous_subtype_val.tendsto t).eventually hV] with z hz
    exact hsub _ (hgj z) ((he z).symm ▸ hz)
  have heq : W ∩ M.value ⁻¹' (Y : Set X) = range (M.point ∘ g) := by
    ext u
    constructor
    · rintro ⟨⟨hj, hk⟩, hy⟩
      let t : T := ⟨_, hk, M.affinePiece_subset j Y hY ⟨M.value u, hy, hj, rfl⟩⟩
      exact ⟨t, congrArg M.point (eq_of_chart_eq (hgj t) hj (he t))⟩
    · rintro ⟨t, rfl⟩
      exact ⟨⟨hgj t, (he t).symm ▸ t.property.1⟩, hg t⟩
  rw [heq]
  exact isCompact_range hc

end ZilberPink.Coordinates.ProjectiveModel
