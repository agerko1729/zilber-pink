import ZilberPink.AAERoots
import ZilberPink.AAERank

/-!
# Lifting a nearby tail through a system of polynomial equations
-/

namespace ZilberPink.Precision

open Separation Coordinates MvPolynomial Filter
open scoped Topology
noncomputable section

variable {n : ℕ} {I : Type} [Fintype I] {K : CoeffField} [NumberField K] {B D : ℕ} {x : Vec n}
    {P : PrimeChart.Spec n} {z : ℂ}

theorem roots_of_tests (hr : Module.finrank ℚ K ≤ B) (hD : 0 < D) (hd : D ≤ 2^B)
    (ht : ∀ q ∈ tests (Fin n) (projectionCost n B), eval x q = 0 → q ∈ P.asIdeal)
    (p : I → JetRing (n+1)) (hp : ∀ i, (p i).totalDegree ≤ B ∧ ClearPoly K D B (p i))
    (hz : ∀ i, eval (Fin.cons z x) (p i) = 0) {U : Set ℂ} (hU : U ∈ 𝓝 z) :
    ∀ᶠ y in 𝓝 x, y ∈ PrimeChart.locus P → ∃ w ∈ U, ∀ i, eval (Fin.cons w y) (p i) = 0 := by
  let f := fun i => finSuccEquiv ℂ n (p i)
  let F := fun y i => (f i).map (eval y)
  have hf (i j) : ((f i).coeff j).totalDegree ≤ B ∧ ClearPoly K D B ((f i).coeff j) := by
    constructor
    · by_cases he : (f i).coeff j = 0
      · simp [he]
      exact ((Nat.le_add_right ..).trans (totalDegree_coeff_finSuccEquiv_add_le _ _ he)).trans (hp i).1
    intro e
    simp only [f,finSuccEquiv_coeff_coeff]
    exact (hp i).2 _
  have hF (y i) : (F y i).natDegree ≤ B := by
    apply Polynomial.natDegree_map_le.trans
    rw [show f i = finSuccEquiv ℂ n (p i) from rfl,natDegree_finSuccEquiv]
    exact (degreeOf_le_totalDegree _ _).trans (hp i).1
  have hc (i j) : Continuous (fun y => (F y i).coeff j) := by
    simp only [F,Polynomial.coeff_map]
    exact ((f i).coeff j).continuous_eval
  have hR (k) : ∀ᶠ y in 𝓝 x, y ∈ PrimeChart.locus P →
      (Univariate.high B (F y) k).rank = (Univariate.high B (F x) k).rank := by
    let A : Matrix (Fin (2*B+1)) (I × Fin (B+1)) (JetRing n) := fun i j =>
      if k ≤ i.val ∧ j.2.val ≤ i.val then (f j.1).coeff (i.val-j.2.val) else 0
    have hA (i j) : (A i j).totalDegree ≤ B ∧ ClearPoly K D B (A i j) := by
      unfold A
      split
      · exact hf _ _
      exact ⟨by simp,fun e => by rw [coeff_zero]; exact Clear.zero ..⟩
    have he (y) : A.map (eval y) = Univariate.high B (F y) k := by
      ext i j
      simp only [Matrix.map_apply,Univariate.high,Univariate.column,Polynomial.coeff_X_pow_mul',
        F,Polynomial.coeff_map,A,ite_and]
      split_ifs <;> rfl
    simpa only [he] using eventually_rank_of_tests hr hD hd ht A (by simp) hA
  have hzero (i) : (F x i).eval z = 0 := by
    exact (eval_eq_eval_mv_eval' _ _ _).symm.trans (hz i)
  filter_upwards [Univariate.nearby_roots hF hc hR hzero hU] with y hy hP
  obtain ⟨w,hw,hh⟩ := hy hP
  exact ⟨w,hw,fun i => (eval_eq_eval_mv_eval' _ _ _).trans (hh i)⟩

end
end ZilberPink.Precision
