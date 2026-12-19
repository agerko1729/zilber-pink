import ZilberPink.ACWChain

/-!
# The weight grading is its own Hodge adjoint
-/

namespace ZilberPink.Coordinates.SplitLimit

open Matrix WeightEstimate Set
open scoped ComplexOrder

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B N Y : Mat r}

theorem Relations.sharp_chain (h : Relations w a Q B N Y) (l : ℕ) (u : ℕ → Vec r)
    (h₀ : u (l+1) = 0) (hn : ∀ j, N.mulVec (u j) = u (j+1))
    (hy : ∀ j ≤ l, Y.mulVec (u j) = (((l:ℝ) - 2*j : ℝ):ℂ) • u j) (j : ℕ) (hj : j ≤ l) :
    (sharp w a B Y).mulVec (u j) = Y.mulVec (u j) ∧
      (sharp w a B N).mulVec (u j) = (coeff l j : ℂ) • u (j-1) := by
  let f := fun j => innerR (weilForm w a Q B) (u j) (u j)
  let d := fun j => f j - coeff l j * f (j-1)
  let e := fun j => deviation w a Q B N Y (u j) (u (j-1)) (l - 2*(j:ℝ)) (coeff l j)
  have hd : d (l+1) = 0 := by simp [d,f,h₀,coeff,innerR]
  have he (j) (hj : j ≤ l) : e j = d (j+1) - coeff l j * d j := by
    have hh : coeff l j = 0 ∨ N.mulVec (u (j-1)) = u j := by
      by_cases he : j = 0
      · exact Or.inl (by simp [he,coeff])
      exact Or.inr (by rw [hn,Nat.sub_add_cancel (by omega)])
    unfold e d f
    rw [h.deviation_eq _ _ _ _ (hy j hj) hh,hn,Nat.add_sub_cancel,← coeff_diff]
    ring
  have hz := chain_equality l d e hd (fun _ _ => h.deviation_nonneg ..) he j hj
  obtain ⟨hy',hn'⟩ := h.sharp_of_zero _ _ _ _ hz
  exact ⟨hy'.trans (hy j hj).symm,hn'⟩

theorem Relations.self (D : Chains N) (h : Relations w a Q B N D.Y) : sharp w a B D.Y = D.Y := by
  apply D.matrix_ext
  rintro ⟨i,j⟩
  let u := fun t => (N^t).mulVec (D.v i)
  have hn (t : ℕ) : N.mulVec (u t) = u (t+1) := by unfold u; rw [mulVec_mulVec,← pow_succ']
  have hy t (ht : t ≤ D.l i) : D.Y.mulVec (u t) = (((D.l i:ℝ)-2*t:ℝ):ℂ) • u t := by
    have he := D.Y_basis ⟨i,⟨t,by omega⟩⟩
    rw [D.basis_eq] at he
    simpa [u,Chains.grade] using he
  rw [D.basis_eq]
  exact (h.sharp_chain _ u (D.nil i) hn hy _ (Nat.lt_succ_iff.mp j.isLt)).1

end
end ZilberPink.Coordinates.SplitLimit
