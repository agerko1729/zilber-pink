import ZilberPink.ComplexPaths
import ZilberPink.ProjectiveArc
import ZilberPink.ProjectiveConnected

/-!
# Classical paths in irreducible subvarieties

Any point of a nonempty relative Zariski open can be joined
inside that open to a smaller open admitting an analytic cover.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    {Y : Subvariety X} {D : Set X}

/-- Classical path connectedness also holds in the presence of singular points. -/
theorem isPathConnected_diff (hD : IsClosed D) (hn : ¬ (Y : Set X) ⊆ D) :
    IsPathConnected (M.value ⁻¹' ((Y : Set X) \ D)) := by
  obtain ⟨E, hE, hDE, hne, hc⟩ := M.exists_analyticCover_diff_subset hD hn
  obtain ⟨x, hx, hxE⟩ := not_subset.mp hne
  have hp := hc.isPathConnected_points ⟨x, hx, hxE⟩
  have hsub : M.value ⁻¹' ((Y : Set X) \ E) ⊆ M.value ⁻¹' ((Y : Set X) \ D) :=
    fun _ h => ⟨h.1, fun hz => h.2 (hDE hz)⟩
  refine ⟨M.point x, hsub ⟨hx, hxE⟩, ?_⟩
  intro z hz
  obtain ⟨u, hu, hu₀, hu'⟩ := M.exists_arc_diff hE hne hz.1 (M.near_of_forall (M.value z) (fun _ => trivial))
  have hmem (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) : M.point (u s) ∈ M.value ⁻¹' ((Y : Set X) \ E) :=
    (hu' s hs).2
  have he : (M.point ∘ u) 0 = z := by simp [hu₀]
  have hj : JoinedIn (M.value ⁻¹' ((Y : Set X) \ D)) z (M.point (u 1)) := by
    refine JoinedIn.ofLine hu he rfl ?_
    rintro _ ⟨s, hs, rfl⟩
    rcases hs.1.eq_or_lt with rfl | hs'
    · rwa [he]
    · exact hsub (hmem s ⟨hs', hs.2⟩)
  exact ((hp.joinedIn _ ⟨hx, hxE⟩ _ (hmem 1 ⟨zero_lt_one, le_rfl⟩)).mono hsub).trans hj.symm

theorem isPathConnected_subvariety (Y : Subvariety X) : IsPathConnected (M.value ⁻¹' (Y : Set X)) := by
  simpa only [diff_empty] using M.isPathConnected_diff (Y := Y)
    isClosed_empty (fun h => Y.isIrreducible.nonempty.ne_empty (subset_empty_iff.mp h))

theorem pathConnected_points [IrreducibleSpace X] : PathConnectedSpace M.Points :=
  pathConnectedSpace_iff_univ.mpr (M.isPathConnected_subvariety (whole X))

end ZilberPink.Coordinates.ProjectiveModel
