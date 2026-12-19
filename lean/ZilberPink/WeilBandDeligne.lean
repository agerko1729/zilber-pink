import ZilberPink.TowerBasisWeights
import ZilberPink.MixedCuspLimit

/-! # Comparing the Deligne and Jordan splittings of a limiting filtration -/

namespace ZilberPink.Coordinates.WeightEstimate.Chains.LimitFiltration

open Matrix Module HodgeMinors SplitLimit

noncomputable section

variable {r : ℕ} {N L B : Mat r} {w : ℤ} {a : Fin r → ℤ} {D : Chains N}
    (h : D.LimitFiltration w a L)

/-- Take the leading Jordan weight component of each Deligne summand. -/
def comparison : Mat r :=
  LinearMap.toMatrix' (∑ j ∈ D.weights, (D.project j).mulVecLin.comp (h.mixed.projectWeight j))

theorem comparison_coord (s : D.Index) (v : Vec r) :
    D.B.coord s (h.comparison.mulVec v) = D.B.coord s (h.mixed.projectWeight (D.grade s) v) := by
  classical
  rw [comparison,LinearMap.toMatrix'_mulVec,LinearMap.sum_apply,map_sum]
  simp [LinearMap.comp_apply,D.project_coord,D.grade_mem]

theorem comparison_piece {j p : ℤ} {v : Vec r} (hv : v ∈ h.mixed.piece j p) :
    h.comparison.mulVec v = (D.project j).mulVec v := by
  refine D.coord_ext fun s => ?_
  rw [h.comparison_coord,D.project_coord,MixedFiltrations.projectWeight]
  by_cases he : D.grade s = j
  · rw [if_pos he,h.mixed.cut_piece hv (show (j,p) ∈ {i : ℤ × ℤ | i.1 = D.grade s} from he.symm)]
  rw [if_neg he,h.mixed.cut_piece_zero hv (show (j,p) ∉ {i : ℤ × ℤ | i.1 = D.grade s} from Ne.symm he),map_zero]

theorem comparison_lower (k : ℤ) :
    D.level k ≤ (D.level (k-1)).comap (h.comparison-1).mulVecLin := by
  apply h.mixed.W_le
  intro j hj p v hv
  change (h.comparison-1).mulVec v ∈ D.level (k-1)
  rw [sub_mulVec,one_mulVec,h.comparison_piece hv]
  refine (D.mem_level ..).mpr fun s hs => ?_
  rw [map_sub,D.project_coord]
  by_cases he : D.grade s = j
  · rw [if_pos he,sub_self]
  rw [if_neg he,(D.mem_level ..).mp hv.1.1 s (by omega),sub_zero]

theorem comparison_commute (hr : N.map (starRingEnd ℂ) = N) : Commute h.comparison N := by
  have hf := h.morphism hr (fun j v hv => (D.mem_level ..).mpr (D.N_below ((D.mem_level ..).mp hv))) h.lower
  have he : (h.comparison*N).mulVecLin = (N*h.comparison).mulVecLin := by
    apply h.mixed.ext_piece
    intro j p v hv
    have hu : N.mulVec v ∈ h.mixed.piece (j-2) (p-1) := hf.piece _ _ hv
    change (h.comparison*N).mulVec v = (N*h.comparison).mulVec v
    rw [← mulVec_mulVec,← mulVec_mulVec,h.comparison_piece hu,h.comparison_piece hv,mulVec_mulVec,mulVec_mulVec,D.project_N,sub_add_cancel]
  exact D.matrix_ext fun s => LinearMap.congr_fun he _

theorem comparison_step (hb : Leading D a L B) (p : ℤ) (f : ℤ → ℂ) :
    stepSpace a L p ≤ (stepSpace a B p).comap (phase N Complex.I * D.graded f * h.comparison).mulVecLin := by
  change h.mixed.F p ≤ _
  rw [h.mixed.F_eq]
  refine iSup₂_le fun i hi v hv => ?_
  have hc := hb i.1 p v (h.mixed.decF hi hv.1.2) ((D.mem_level ..).mp hv.1.1)
  have he : (D.graded f).mulVec ((D.project i.1).mulVec v) = f i.1 • (D.project i.1).mulVec v := by
    apply D.coord_ext
    intro s
    rw [D.graded_coord,map_smul,D.project_coord]
    split <;> simp_all
  change (phase N Complex.I * D.graded f * h.comparison).mulVec v ∈ stepSpace a B p
  rw [← mulVec_mulVec,← mulVec_mulVec,h.comparison_piece hv,he,mulVec_smul]
  exact Submodule.smul_mem _ _ hc

end
end ZilberPink.Coordinates.WeightEstimate.Chains.LimitFiltration
