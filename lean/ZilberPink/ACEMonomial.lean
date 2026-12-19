import ZilberPink.ACCRowDefs
import ZilberPink.ABRPower

/-!
# Coordinates of the tensor action in a monomial evaluation row
-/

namespace ZilberPink.Coordinates.Tensor

open MvPolynomial DyadicOrbit.MatrixRows

noncomputable section

variable {r d m k : ℕ}

private def Entry (d : ℕ) (f : Mat r → ℂ) : Prop :=
  (∀ T, f T = 0) ∨ ∃ e : Fin r × Fin r →₀ ℕ, e.sum (fun _ a => a) ≤ d ∧
    ∀ T, f T = eval (coordinates T) (monomial e 1)

private theorem entry_one : Entry d (fun _ : Mat r => 1) := by
  exact Or.inr ⟨0,by simp,fun T => by simp⟩

private theorem entry_mul {f g : Mat r → ℂ} (hf : Entry m f) (hg : Entry k g) :
    Entry (m+k) (fun T => f T * g T) := by
  rcases hf with hf | ⟨e,he,hf⟩
  · exact Or.inl fun T => mul_eq_zero_of_left (hf T) _
  rcases hg with hg | ⟨b,hb,hg⟩
  · exact Or.inl fun T => mul_eq_zero_of_right _ (hg T)
  refine Or.inr ⟨e+b,?_,fun T => ?_⟩
  · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    exact Nat.add_le_add he hb
  change f T * g T = _
  rw [hf,hg,← map_mul,monomial_mul,one_mul]

private theorem entry_prod {t : ℕ} (f : Fin t → Mat r → ℂ) (hf : ∀ i, Entry m (f i)) :
    Entry (m*t) (fun T => ∏ i, f i T) := by
  have h (s : Finset (Fin t)) : Entry (m*s.card) (fun T => ∏ i ∈ s, f i T) := by
    induction s using Finset.induction_on with
    | empty => simpa using (entry_one (r := r) (d := 0))
    | @insert i s hi ih =>
      simpa only [Finset.card_insert_of_notMem hi,Nat.mul_succ,Nat.add_comm,Finset.prod_insert hi]
        using entry_mul (hf i) ih
  simpa using h Finset.univ

private theorem pad_entry (i j : Option (Fin r)) : Entry 1 (fun T => pad T i j) := by
  cases i with
  | none => cases j with
    | none => exact entry_one
    | some _ => exact Or.inl fun _ => rfl
  | some i => cases j with
    | none => exact Or.inl fun _ => rfl
    | some j =>
      refine Or.inr ⟨Finsupp.single (i,j) 1,by simp,fun T => ?_⟩
      change T i j = eval (coordinates T) (X (i,j))
      rw [eval_X]
      rfl

private theorem rho_entry (s t : Word r m k) : Entry (m*k) (fun T => rho m k T s t) := by
  apply entry_prod (fun i T => Stack.block (act m T) (s i) (t i))
  intro i
  unfold Stack.block
  split_ifs
  · simpa only [one_mul,act,Plucker.power] using
      entry_prod (fun j T => pad T ((s i).1 j) ((t i).1 j)) (fun j => pad_entry ((s i).1 j) ((t i).1 j))
  exact Or.inl fun _ => rfl

theorem rho_evaluation (hd : m*k ≤ d) (s t : Word r m k) :
    (∀ T : Mat r, rho m k T s t = 0) ∨
      ∃ j : Fin (Poly.width r d), ∀ T : Mat r, rho m k T s t = evaluation d T j := by
  rcases rho_entry s t with h | ⟨e,he,h⟩
  · exact Or.inl h
  let j := Fintype.equivFin (Poly.exponents r d) ⟨e,he.trans hd⟩
  have hj : (Poly.exponent j).val = e := by simp [Poly.exponent,j]
  refine Or.inr ⟨j,fun T => ?_⟩
  change _ = aeval (coordinates T) (Poly.basis ℂ r d j).val
  rw [Poly.basis_val,hj,aeval_eq_eval]
  exact h T

end
end ZilberPink.Coordinates.Tensor
