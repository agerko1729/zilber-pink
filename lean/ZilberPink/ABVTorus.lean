import ZilberPink.ABRFlag
import ZilberPink.SplitTorus

/-!
# The first split-torus character on padded tensors

A padded index contributes zero. On a word the
character exponent is the sum of the first indices.
-/

namespace ZilberPink.Coordinates.Tensor

noncomputable section

variable {r : ℕ} (a : Fin r → ℤ) (d : ℕ) {u : ℂ}

private theorem prod_character (hu : u ≠ 0) (v : Slot r d) :
    (∏ j, (v j).elim 1 (fun i => u^a i)) = u^(∑ j, (v j).elim 0 a) := by
  suffices h : ∀ E : Finset (Fin d),
      (∏ j ∈ E, (v j).elim 1 (fun i => u^a i)) = u^(∑ j ∈ E, (v j).elim 0 a) from h Finset.univ
  intro E
  induction E using Finset.induction_on with
  | empty => simp
  | @insert i E hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add₀ hu]
    cases v i <;> simp

theorem rho_first (hu : u ≠ 0) :
    rho d 1 (Matrix.diagonal (fun i => u^a i)) =
      Matrix.diagonal (fun t => u^firstIndex a t) := by
  ext s t
  simp only [rho,act_diagonal,Plucker.power,Fin.prod_univ_one,Stack.block,Matrix.diagonal_apply]
  by_cases h : s = t
  · subst t
    simp only [if_true,firstIndex,Fin.sum_univ_one,prod_character a d hu]
  rw [if_neg h]
  by_cases h₂ : (s 0).2 = (t 0).2
  · have h₁ : (s 0).1 ≠ (t 0).1 := by
      intro h₁
      apply h
      funext j
      rw [Subsingleton.elim j 0]
      exact Prod.ext h₁ h₂
    rw [if_pos h₂,if_neg h₁]
  · rw [if_neg h₂]

theorem rho_split_first (w : ℤ) {B : Mat r} (hB : B.det ≠ 0) (hu : u ≠ 0) :
    rho d 1 (splitOperator w a B u 1) * rho d 1 B =
      rho d 1 B * Matrix.diagonal (fun t => u^firstIndex a t) := by
  rw [← rho_mul,splitOperator,mul_assoc,B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hB),mul_one,rho_mul]
  simp only [one_zpow,mul_one,rho_first a d hu]

end
end ZilberPink.Coordinates.Tensor
