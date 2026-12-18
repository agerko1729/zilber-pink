import ZilberPink.ConstantRank
import ZilberPink.MarkingSystem

/-!
# Rank of the marking derivative

In a neighborhood of the identity, left multiplication by the inverse
marking and reindexing matrix entries by pairs both preserve the kernel
of the derivative. Thus the locally constant rank of the marking
matrix gives locally constant rank of the complex derivative.
On the fiber of the identity its image is also locally constant.
-/

namespace ZilberPink.Coordinates

open Filter Module
open scoped Topology

variable {d r : ℕ} {Ψ : Vec d → Mat r} {z : Vec d}

/-- A matrix of analytic germs has locally constant rank if the
rational relations of its entries at the center persist. -/
theorem RelationsPersist.eventually_rank_eq {I J : Type} [Fintype I] [Fintype J]
    {M : Vec d → Matrix I J ℂ} (hg : RelationsPersist M)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => M t i j) 0) :
    ∀ᶠ z in 𝓝 (0 : Vec d), (M z).rank = (M 0).rank := by
  have h₀ : ∃ v, (M 0).mulVec v = fun i => ((0 : I → ℚ) i : ℂ) := by
    refine ⟨0, ?_⟩
    ext i
    simp
  exact (eventually_consistent_of_rational_relations ha 0 hg h₀).mono fun _ h => h.1

/-- The marking as a tuple with the usual product norm. -/
def markingTuple (Ψ : Vec d → Mat r) (t : Vec d) (ij : Fin r × Fin r) : ℂ := Ψ t ij.1 ij.2

theorem fderiv_markingTuple (ha : DifferentiableAt ℂ (markingTuple Ψ) z)
    (v : Vec d) (ij : Fin r × Fin r) :
    fderiv ℂ (markingTuple Ψ) z v ij = derivativeAt Ψ z v ij.1 ij.2 := by
  change _ = fderiv ℂ (fun t => markingTuple Ψ t ij) z v
  rw [fderiv_apply ha ij]
  rfl

theorem rank_markingMatrix_eq (hz : (Ψ z).det ≠ 0) :
    (markingMatrix Ψ z).rank = finrank ℂ (derivativeAt Ψ z).range := by
  have hk : (markingMatrix Ψ z).mulVecLin.ker = (derivativeAt Ψ z).ker := by
    ext v
    change (markingMatrix Ψ z).mulVec v = 0 ↔ derivativeAt Ψ z v = 0
    have h := markingMatrix_mulVec_iff (v := v) (A := 0) hz
    rw [mul_zero] at h
    exact h
  have hm := (markingMatrix Ψ z).mulVecLin.finrank_range_add_finrank_ker
  have hd := (derivativeAt Ψ z).finrank_range_add_finrank_ker
  rw [hk] at hm
  exact Nat.add_right_cancel (hm.trans hd.symm)

theorem finrank_fderiv_markingTuple (ha : DifferentiableAt ℂ (markingTuple Ψ) z) :
    finrank ℂ (fderiv ℂ (markingTuple Ψ) z).toLinearMap.range =
      finrank ℂ (derivativeAt Ψ z).range := by
  have hk : (fderiv ℂ (markingTuple Ψ) z).toLinearMap.ker = (derivativeAt Ψ z).ker := by
    ext v
    change fderiv ℂ (markingTuple Ψ) z v = 0 ↔ derivativeAt Ψ z v = 0
    constructor
    · intro h
      ext i j
      exact (fderiv_markingTuple ha v (i, j)).symm.trans (congrFun h (i, j))
    · intro h
      funext ij
      rw [fderiv_markingTuple ha, h]
      rfl
  have hm := (fderiv ℂ (markingTuple Ψ) z).toLinearMap.finrank_range_add_finrank_ker
  have hd := (derivativeAt Ψ z).finrank_range_add_finrank_ker
  rw [hk] at hm
  exact Nat.add_right_cancel (hm.trans hd.symm)

theorem eventually_finrank_fderiv_markingTuple_eq
    (ha : ∀ i j, AnalyticAt ℂ (fun t => Ψ t i j) 0) (h₀ : Ψ 0 = 1)
    (hg : RelationsPersist (markingMatrix Ψ)) :
    ∀ᶠ z in 𝓝 (0 : Vec d), finrank ℂ (fderiv ℂ (markingTuple Ψ) z).toLinearMap.range =
      finrank ℂ (fderiv ℂ (markingTuple Ψ) 0).toLinearMap.range := by
  have hf : AnalyticAt ℂ (markingTuple Ψ) 0 := analyticAt_pi_iff.mpr fun ij => ha ij.1 ij.2
  have hd : (Ψ 0).det ≠ 0 := by simp [h₀]
  filter_upwards [hg.eventually_rank_eq (markingMatrix_analytic ha h₀),
    (analytic_det_frame ha).continuousAt.eventually_ne hd, hf.eventually_analyticAt] with z hr hz h
  rw [finrank_fderiv_markingTuple h.differentiableAt, ← rank_markingMatrix_eq hz,
    finrank_fderiv_markingTuple hf.differentiableAt, ← rank_markingMatrix_eq hd, hr]

/-- On the fiber of the identity, the image of the derivative is
constant in a neighborhood of the origin. -/
theorem eventually_range_derivativeAt_eq
    (ha : ∀ i j, AnalyticAt ℂ (fun t => Ψ t i j) 0) (h₀ : Ψ 0 = 1)
    (hg : RelationsPersist (markingMatrix Ψ)) :
    ∀ᶠ z in 𝓝 (0 : Vec d), Ψ z = 1 → (derivativeAt Ψ z).range = (tangentMap Ψ).range := by
  have hf : AnalyticAt ℂ (markingTuple Ψ) 0 := analyticAt_pi_iff.mpr fun ij => ha ij.1 ij.2
  have hr := eventually_finrank_fderiv_markingTuple_eq ha h₀ hg
  have hfib := ConstantRank.range_le_on_fiber hf (hr.mono fun _ he => he.le)
  filter_upwards [hr, hfib, hf.eventually_analyticAt] with z hrz hle hfz he
  have hh : markingTuple Ψ z = markingTuple Ψ 0 := by
    funext ij
    simp only [markingTuple, he, h₀]
  change (derivativeAt Ψ z).range = (derivativeAt Ψ 0).range
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := hle hh (show fderiv ℂ (markingTuple Ψ) z v ∈
      (fderiv ℂ (markingTuple Ψ) z).toLinearMap.range from ⟨v, rfl⟩)
    refine ⟨w, ?_⟩
    ext i j
    exact (fderiv_markingTuple hf.differentiableAt w (i, j)).symm.trans
      ((congrFun hw (i, j)).trans (fderiv_markingTuple hfz.differentiableAt v (i, j)))
  · rwa [finrank_fderiv_markingTuple hfz.differentiableAt,
      finrank_fderiv_markingTuple hf.differentiableAt] at hrz

end ZilberPink.Coordinates
