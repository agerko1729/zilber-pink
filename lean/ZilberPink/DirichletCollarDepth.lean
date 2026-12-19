import ZilberPink.YDMollify

/-!
# Distance to the frontier from the interior of a compact planar region
-/

namespace ZilberPink.Energy.Dirichlet.Collar

open Set Filter Metric
open scoped Topology
noncomputable section

def depth (D : Set ℂ) (z : ℂ) := infDist z (interior D)ᶜ

variable {D : Set ℂ} {z : ℂ}

theorem depth_lipschitz (D : Set ℂ) : LipschitzWith 1 (depth D) := lipschitz_infDist_pt _

theorem depth_zero (h : z ∉ interior D) : depth D z = 0 := infDist_zero_of_mem h

private theorem outside_nonempty (hc : IsCompact D) : (interior D)ᶜ.Nonempty := by
  by_contra! hn
  apply hc.ne_univ
  refine eq_univ_of_forall fun x => interior_subset ?_
  by_contra hx
  exact notMem_empty x (hn ▸ (show x ∈ (interior D)ᶜ from hx))

theorem depth_pos (hc : IsCompact D) (h : z ∈ interior D) : 0 < depth D z := by
  apply (infDist_pos_iff_notMem_closure (outside_nonempty hc)).mp
  rw [isOpen_interior.isClosed_compl.closure_eq]
  exact not_not.mpr h

theorem nearest (hc : IsCompact D) (hz : z ∈ D) :
    ∃ y ∈ frontier D, dist z y = depth D z := by
  by_cases h : z ∈ interior D
  · obtain ⟨y,hy,he⟩ := isOpen_interior.isClosed_compl.exists_infDist_eq_dist (outside_nonempty hc) z
    have hsub : ball z (depth D z) ⊆ D := ball_infDist_compl_subset.trans interior_subset
    have hh := closure_mono hsub
    rw [closure_ball z (depth_pos hc h).ne'] at hh
    exact ⟨y,⟨hh (mem_closedBall'.mpr he.symm.le),hy⟩,he.symm⟩
  · exact ⟨z,⟨subset_closure hz,h⟩,(dist_self _).trans (depth_zero h).symm⟩

end
end ZilberPink.Energy.Dirichlet.Collar
