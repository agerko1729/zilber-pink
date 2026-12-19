import ZilberPink.FAProjector

/-!
# A frame formed from two conjugate filtration steps
-/

namespace ZilberPink.Coordinates.JointCusp.StepFrame

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix SplitAnalytic
variable {r : ℕ} {w : ℤ} (a : Fin r → ℤ) (τ : Equiv.Perm (Fin r)) (p : ℤ) (L : Mat r)

def matrix : Mat r := fun i j => if p ≤ a j then L i j else star (L i (τ j))

theorem upper {v : Vec r} (h : v ∈ step a L p) :
    ∃ u : Vec r, (matrix a τ p L).mulVec u = v ∧ ∀ j, above p (a j) * u j = u j := by
  obtain ⟨u,hu,rfl⟩ := h
  refine ⟨u,?_,fun j => ?_⟩
  · ext i
    unfold Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl fun j _ => ?_
    change matrix a τ p L i j * u j = L i j * u j
    by_cases hj : p ≤ a j
    · simp [matrix,hj]
    rw [hu j hj,mul_zero,mul_zero]
  by_cases hj : p ≤ a j
  · simp [above,hj]
  rw [hu j hj,mul_zero]

theorem lower (hτ : ∀ i, a (τ i) = w - a i) {v : Vec r} (h : star v ∈ step a L (w + 1 - p)) :
    ∃ u : Vec r, (matrix a τ p L).mulVec u = v ∧ ∀ j, above p (a j) * u j = 0 := by
  obtain ⟨u,hu,hv⟩ := h
  have hz (j : Fin r) (hj : p ≤ a j) : u (τ j) = 0 := by
    apply hu
    change ¬ w + 1 - p ≤ a (τ j)
    rw [hτ]
    omega
  refine ⟨fun i => star (u (τ i)),?_,fun j => ?_⟩
  · ext i
    have he : (∑ j, L i (τ j) * u (τ j)) = star (v i) :=
      (Equiv.sum_comp τ (fun j => L i j * u j)).trans (congrFun hv i)
    rw [← star_star (v i),← he,star_sum]
    unfold Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl fun j _ => ?_
    change matrix a τ p L i j * star (u (τ j)) = star (L i (τ j) * u (τ j))
    by_cases hj : p ≤ a j
    · simp [hz j hj]
    simp [matrix,hj]
  by_cases hj : p ≤ a j
  · simp [hz j hj]
  simp [above,hj]
end
end ZilberPink.Coordinates.JointCusp.StepFrame
