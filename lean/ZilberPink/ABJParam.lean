import ZilberPink.ABJInverse
import ZilberPink.WordPolynomial

/-!
# Interpolation between two lists of parameters
-/

namespace ZilberPink.Coordinates.Jets

open Filter Module MvPolynomial
open scoped Topology
noncomputable section

open MatrixWords

def torusIndex {k : ℕ} (i : Fin k) (j : Pair) : (Fin k × Bool) × Bool := ((i,j.1),j.2)

theorem exists_parameter_curve {k : ℕ} (U V : Fin k → Pair → ℂ)
    (hu : ∀ i, InversePair (U i)) (hv : ∀ i, InversePair (V i)) :
    ∃ (D : Polynomial ℂ) (f : ℂ → (Fin k × Bool) × Bool → ℂ), D.eval 0 ≠ 0 ∧ D.eval 1 ≠ 0 ∧
      CurveBound D (k*2+1) f ∧ (∀ t, D.eval t ≠ 0 → ∀ i, InversePair (f t ∘ torusIndex i)) ∧
      (fun i => f 0 ∘ torusIndex i) = U ∧ (fun i => f 1 ∘ torusIndex i) = V := by
  let Q := fun x : Fin k × Bool => linearPath (U x.1 (x.2,false)) (V x.1 (x.2,false))
  let D := ∏ i, Q i
  let f := torusCurve Q
  have hd (t) : D.eval t ≠ 0 ↔ ∀ i, (Q i).eval t ≠ 0 := by
    simp only [D,Polynomial.eval_prod,Finset.prod_ne_zero_iff,Finset.mem_univ,forall_true_left]
  have hp (t) (W : Fin k → Pair → ℂ) (hW : ∀ i, InversePair (W i))
      (he : ∀ i, (Q i).eval t = W i.1 (i.2,false)) :
      D.eval t ≠ 0 ∧ (fun i => f t ∘ torusIndex i) = W := by
    refine ⟨(hd t).mpr (fun i => ?_),?_⟩
    · rw [he]
      exact left_ne_zero_of_mul ((hW i.1 i.2).trans_ne one_ne_zero)
    funext i j
    rcases j with ⟨j,_|_⟩
    · exact he (i,j)
    change ((Q (i,j)).eval t)⁻¹ = _
    rw [he]
    exact (eq_inv_of_mul_eq_one_right (hW i j)).symm
  have h₀ := hp 0 U hu fun _ => linearPath_zero _ _
  have h₁ := hp 1 V hv fun _ => linearPath_one _ _
  refine ⟨D,f,h₀.1,h₁.1,?_,?_,h₀.2,h₁.2⟩
  · simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using
      curveBound_torus Q (fun _ => degree_linearPath _ _)
  intro t ht i j
  exact mul_inv_cancel₀ ((hd t).mp ht (i,j))

end
end ZilberPink.Coordinates.Jets
