import ZilberPink.MOMatrixGroup
import ZilberPink.MTBlock

/-!
# Independent directions from loops fixing a summand
-/

namespace ZilberPink.Coordinates.HodgeSum

open Set MatrixWords

variable {r s : ℕ} {H : Set (Mat (r + s))}

theorem regular_one_block (i j : Fin (r + s)) :
    FrameRegular (fun A : Mat s => block (1 : Mat r) A i j) := by
  induction i using Fin.addCases <;> induction j using Fin.addCases
  · simp only [block_ll]; exact FrameRegular.const _
  · simp only [block_lr]; exact FrameRegular.const _
  · simp only [block_rl]; exact FrameRegular.const _
  · simp only [block_rr]; exact FrameRegular.entry _ _

theorem one_block_closure (hH : RationalGroup H) (Γ : Subgroup (RationalChange s))
    (h : ∀ e ∈ Γ, block (1 : Mat r) e.l ∈ H) : MapsTo (block (1 : Mat r)) (matrixClosure Γ) H := by
  apply hH.mapsTo_frameClosure regular_one_block
  · rintro _ ⟨e, _, rfl⟩
    exact e.det_left_ne_zero
  · intro A ha
    rw [block_det, Matrix.det_one, one_mul]
    exact ha.1
  rintro _ ⟨e, he, rfl⟩
  exact h _ he

theorem block_lie {G : Set (Mat s)} (h : MapsTo (block (1 : Mat r)) G H) :
    MapsTo (block (0 : Mat r)) (lie G) (lie H) := by
  rintro B ⟨f, hf, hg, hd⟩
  refine ⟨fun t => block 1 (f t), by simp only [hf, block_one], hg.mono fun _ hx => h hx, ?_⟩
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases
  · simp only [block_ll]; exact ⟨analyticAt_const, deriv_const ..⟩
  · simp only [block_lr]; exact ⟨analyticAt_const, deriv_const ..⟩
  · simp only [block_rl]; exact ⟨analyticAt_const, deriv_const ..⟩
  · simp only [block_rr]; exact hd _ _

end ZilberPink.Coordinates.HodgeSum
