import ZilberPink.CornerStepTotal
import ZilberPink.StepFrameWeight

/-! # Determinants of diagonal tower rescalings -/

namespace ZilberPink.Coordinates.JointCusp.Corner

open Matrix Module Tower
noncomputable section

variable {r k : ℕ} {T : List (Index k)} {y : Index k → ℝ}

theorem factor_zero (y : Index k → ℝ) (T : List (Index k)) : factor y (fun _ => 0) T = 1 := by
  induction T with
  | nil => simp [factor]
  | cons I T ih => simp [factor,ih]

theorem factor_sum {ι : Type*} (hy : admissible y 1 T) (s : Finset ι) (m : ι → Index k → ℤ) :
    factor y (fun I => ∑ i ∈ s, m i I) T = ∏ i ∈ s, factor y (m i) T := by
  classical
  induction s using Finset.induction with
  | empty => simp [factor_zero]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi,Finset.prod_insert hi,StepFrame.factor_product hy,ih]

theorem column_sum (hy : admissible y 1 T) (m : Fin r → Index k → ℤ) (a : Index k → ℤ)
    (he : ∀ I ∈ T++[Finset.univ], ∑ i, m i I = a I) :
    ∏ i, factor y (m i) T = factor y a T := by
  rw [← factor_sum hy]
  exact le_antisymm (StepFrame.factor_comp hy (fun I hI => (he I hI).le)) (StepFrame.factor_comp hy fun I hI => (he I hI).ge)

theorem diagonal_sqrt (s : Fin r → ℝ) (hs : ∀ i, 0 ≤ s i) :
    ‖(diagonal (fun i => (Real.sqrt (s i):ℂ))).det‖^2 = ∏ i, s i := by
  simp only [det_diagonal,norm_prod,Complex.norm_real,Real.norm_eq_abs,← Finset.prod_pow,sq_abs,Real.sq_sqrt (hs _)]

theorem total_product {N : Fin k → Mat r} {S : FaceSystem N} {m : Fin r → Index k → ℤ}
    {b : Basis (Fin r) ℂ (Vec r)} (hb : S.Adapted (T++[Finset.univ]) b m) (hy : admissible y 1 T) :
    ∏ i, factor y (m i) T = 1 := by
  rw [column_sum hy m (fun _ => 0) (fun I hI => (S.chains I).adapted_sum (hb I hI)),factor_zero]

end
end ZilberPink.Coordinates.JointCusp.Corner
