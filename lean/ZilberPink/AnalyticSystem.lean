import ZilberPink.GapDirections
import ZilberPink.PeriodFrame

/-!
# Local analytic solutions of linear systems

Select a full-rank minor at the center and invert this same minor nearby.
If the rank does not increase, the selected rows suffice to solve every
consistent system. No independence of the full set of columns is needed.
-/

namespace ZilberPink.Coordinates

open Filter MinorCorrection
open scoped Topology

variable {I J : Type*} {s r : ℕ}

/-- Solve on the selected rows, using only the selected columns. -/
noncomputable def minorSolution (A : Matrix I J ℂ) (row : Fin r → I)
    (col : Fin r → J) (b : I → ℂ) : J → ℂ :=
  embed col (((A.submatrix row col)⁻¹).mulVec (b ∘ row))

variable [Fintype J]

theorem mulVec_minorSolution (A : Matrix I J ℂ) (row : Fin r → I)
    (col : Fin r → J) {b : I → ℂ} (hr : A.rank ≤ r)
    (hd : (A.submatrix row col).det ≠ 0) (h : ∃ v, A.mulVec v = b) :
    A.mulVec (minorSolution A row col b) = b := by
  have he : (A.submatrix row col).rank = r := by
    simpa using (Matrix.linearIndependent_rows_of_det_ne_zero hd).rank_matrix
  have hf : A.rank = r := le_antisymm hr (he.ge.trans (A.rank_submatrix_le row col))
  obtain ⟨v, rfl⟩ := h
  have hh := mulVec_corrected A row col hf hd v
  rw [corrected, Matrix.mulVec_sub, sub_eq_zero] at hh
  exact hh.symm

variable {M : Vec s → Matrix I J ℂ}

theorem analyticAt_minorSolution (hM : ∀ i j, AnalyticAt ℂ (fun z => M z i j) 0)
    (row : Fin r → I) (col : Fin r → J) (hd : ((M 0).submatrix row col).det ≠ 0)
    {b : Vec s → I → ℂ} (hb : ∀ i, AnalyticAt ℂ (fun z => b z i) 0) :
    AnalyticAt ℂ (fun z => minorSolution (M z) row col (b z)) 0 := by
  classical
  let A := fun z => (M z).submatrix row col
  have ha : ∀ i j, AnalyticAt ℂ (fun z => A z i j) 0 := fun i j => hM (row i) (col j)
  have hv (i : Fin r) : AnalyticAt ℂ (fun z => ((A z)⁻¹).mulVec (b z ∘ row) i) 0 := by
    unfold Matrix.mulVec dotProduct
    exact Finset.analyticAt_fun_sum _ (fun j _ =>
      (analytic_inverse_frame ha hd i j).fun_mul (hb (row j)))
  apply analyticAt_pi_iff.mpr
  intro j
  simp only [minorSolution, embed, Finset.sum_apply, Pi.single_apply]
  apply Finset.analyticAt_fun_sum
  intro i _
  by_cases h : j = col i
  · simp only [if_pos h]
    exact hv i
  · simp only [if_neg h]
    exact analyticAt_const

variable [Fintype I]

/-- The rank at the center is a lower bound in a neighborhood of the center. -/
theorem eventually_rank_ge_center (hM : ∀ i j, AnalyticAt ℂ (fun z => M z i j) 0) :
    ∀ᶠ z in 𝓝 (0 : Vec s), (M 0).rank ≤ (M z).rank := by
  obtain ⟨row, col, hd⟩ := exists_fullRank_minor (M 0)
  let A := fun z => (M z).submatrix row col
  have ha : ∀ i j, AnalyticAt ℂ (fun z => A z i j) 0 := fun i j => hM (row i) (col j)
  filter_upwards [(analytic_det_frame ha).continuousAt.eventually_ne hd] with z hz
  have he : (A z).rank = (M 0).rank := by
    simpa using (Matrix.linearIndependent_rows_of_det_ne_zero hz).rank_matrix
  exact he.ge.trans ((M z).rank_submatrix_le row col)

/-- A locally consistent system of constant rank has an analytic solution
even when its right-hand side varies analytically. -/
theorem exists_analytic_solution_varying (hM : ∀ i j, AnalyticAt ℂ (fun z => M z i j) 0)
    {b : Vec s → I → ℂ} (hb : ∀ i, AnalyticAt ℂ (fun z => b z i) 0)
    (h : ∀ᶠ z in 𝓝 (0 : Vec s), (M z).rank ≤ (M 0).rank ∧ ∃ v, (M z).mulVec v = b z) :
    ∃ u : Vec s → J → ℂ, AnalyticAt ℂ u 0 ∧ ∀ᶠ z in 𝓝 (0 : Vec s), (M z).mulVec (u z) = b z := by
  obtain ⟨row, col, hd⟩ := exists_fullRank_minor (M 0)
  let A := fun z => (M z).submatrix row col
  have ha : ∀ i j, AnalyticAt ℂ (fun z => A z i j) 0 := fun i j => hM (row i) (col j)
  refine ⟨_, analyticAt_minorSolution hM row col hd hb, ?_⟩
  filter_upwards [h, (analytic_det_frame ha).continuousAt.eventually_ne hd] with z hz hd'
  exact mulVec_minorSolution (M z) row col hz.1 hd' hz.2

/-- In the fixed right-hand side case, consistency at the center already
follows from consistency throughout a neighborhood. -/
theorem exists_analytic_solution (hM : ∀ i j, AnalyticAt ℂ (fun z => M z i j) 0)
    {b : I → ℂ}
    (h : ∀ᶠ z in 𝓝 (0 : Vec s), (M z).rank ≤ (M 0).rank ∧ ∃ v, (M z).mulVec v = b) :
    ∃ u : Vec s → J → ℂ, AnalyticAt ℂ u 0 ∧ ∀ᶠ z in 𝓝 (0 : Vec s), (M z).mulVec (u z) = b :=
  exists_analytic_solution_varying hM (b := fun _ => b) (fun _ => analyticAt_const) h

end ZilberPink.Coordinates
