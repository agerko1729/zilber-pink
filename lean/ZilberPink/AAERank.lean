import ZilberPink.AAEBudget
import ZilberPink.GapDirections

/-!
# Local rank constancy on the base locus
-/

namespace ZilberPink.Precision

open Separation Coordinates MvPolynomial Filter
open scoped Topology
noncomputable section

variable {n : ℕ} {I J : Type} [Fintype I] [Fintype J]

omit [Fintype I] in
private theorem minor_le (A : Matrix I J ℂ) {k : ℕ} (s : Fin k → I) (t : Fin k → J)
    (hd : (A.submatrix s t).det ≠ 0) : k ≤ A.rank := by
  have he : (A.submatrix s t).rank = k := by
    simpa using (Matrix.linearIndependent_rows_of_det_ne_zero hd).rank_matrix
  exact he.ge.trans (A.rank_submatrix_le s t)

theorem eventually_rank_of_tests {K : CoeffField} [NumberField K] {B D : ℕ} {x : Vec n}
    {P : PrimeChart.Spec n} (hr : Module.finrank ℚ K ≤ B) (hD : 0 < D) (hd : D ≤ 2^B)
    (ht : ∀ q ∈ tests (Fin n) (projectionCost n B), eval x q = 0 → q ∈ P.asIdeal)
    (A : Matrix I J (JetRing n)) (hi : Fintype.card I ≤ 2*B+1)
    (hA : ∀ i j, (A i j).totalDegree ≤ B ∧ ClearPoly K D B (A i j)) :
    ∀ᶠ y in 𝓝 x, y ∈ PrimeChart.locus P → (A.map (eval y)).rank = (A.map (eval x)).rank := by
  let E := fun y => A.map (eval y)
  have he (k : ℕ) (s : Fin k → I) (t : Fin k → J) (y) :
      eval y (A.submatrix s t).det = ((E y).submatrix s t).det :=
    (eval y).map_det _
  obtain ⟨s,t,hst⟩ := MinorCorrection.exists_fullRank_minor (E x)
  have hn : eval x (A.submatrix s t).det ≠ 0 := by rwa [he]
  filter_upwards [(A.submatrix s t).det.continuous_eval.continuousAt.eventually_ne hn] with y hny hy
  rw [he] at hny
  refine le_antisymm ?_ (minor_le (E y) s t hny)
  obtain ⟨a,b,hab⟩ := MinorCorrection.exists_fullRank_minor (E y)
  apply minor_le (E x) a b
  intro h
  have hb := determinant_test ((E y).rank_le_card_height.trans hi) hr hD hd (A.submatrix a b)
    (fun i j => hA _ _)
  exact hab ((he _ a b y).symm.trans (hy _ (ht _ hb ((he _ a b x).trans h))))

end
end ZilberPink.Precision
