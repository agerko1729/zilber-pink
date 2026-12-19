import ZilberPink.ACCEntries
import ZilberPink.ABWMatrix

/-!
# Polynomial growth for the action on coefficients

The exponent depends only on matrix rank and degree.
It is independent of the chosen group and generators.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace MatrixRows

open MvPolynomial

variable {Γ : Type} [Group Γ] {r d : ℕ}

namespace Poly

private theorem integer_bound {I : Type} (p : MvPolynomial I ℤ) :
    ∃ b : ℕ, ∀ h (x : I → ℤ), (∀ i, (x i).natAbs ≤ h) → (eval x p).natAbs ≤ (2+h)^b := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.natAbs,fun h x _ => ?_⟩
    rw [eval_C]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  | add p q hp hq =>
    obtain ⟨b,hb⟩ := hp
    obtain ⟨c,hc⟩ := hq
    refine ⟨max b c + 1,fun h x hx => ?_⟩
    have hb' := (hb h x hx).trans (Nat.pow_le_pow_right (by omega) (le_max_left b c))
    have hc' := (hc h x hx).trans (Nat.pow_le_pow_right (by omega) (le_max_right b c))
    rw [eval_add,pow_succ]
    refine ((Int.natAbs_add_le _ _).trans (Nat.add_le_add hb' hc')).trans ?_
    rw [← mul_two]
    exact Nat.mul_le_mul_left _ (by omega)
  | mul_X p j hp =>
    obtain ⟨b,hb⟩ := hp
    refine ⟨b+1,fun h x hx => ?_⟩
    rw [eval_mul,eval_X,Int.natAbs_mul,pow_succ]
    exact Nat.mul_le_mul (hb h x hx) ((hx j).trans (by omega))

theorem coefficient_bound (r d : ℕ) :
    ∃ b : ℕ, ∀ h (B : Matrix (Fin r) (Fin r) ℤ), (∀ i j, (B i j).natAbs ≤ h) →
      ∀ i j : Fin (width r d), (entry B i j).natAbs ≤ (2+h)^b := by
  choose b hb using fun a : Fin (width r d) × Fin (width r d) => integer_bound (universal a.1 a.2)
  refine ⟨Finset.univ.sup b,fun h B hB i j => ?_⟩
  have he := hb (i,j) h (coordinates B) fun a => hB a.1 a.2
  have hh : eval (coordinates B) (universal i j) = entry B i j := by
    rw [← eval_universal B i j]
    rfl
  rw [hh] at he
  exact he.trans (Nat.pow_le_pow_right (by omega) (Finset.le_sup (Finset.mem_univ (i,j))))

end Poly

open ShortRows

theorem smallMatrix_coefficient (r d : ℕ) :
    ∃ b : ℕ, ∀ {Γ : Type} [Group Γ] (τ : Γ →* Matrix (Fin r) (Fin r) R)
      (g : Γ) (h : ℕ) (B : Matrix (Fin r) (Fin r) ℤ), B.map (Int.castRingHom R) = τ g →
      (∀ i j, (B i j).natAbs ≤ h) → SmallMatrix (coefficientAction τ d) g ((Poly.width r d)^2 * (2+h)^b) := by
  obtain ⟨b,hb⟩ := Poly.coefficient_bound r d
  refine ⟨b,?_⟩
  intro Γ _ τ g h B he hB
  let A : Fin (Poly.width r d) → ZVec (Poly.width r d) := fun j i => Poly.entry B i j
  refine ⟨1,A,one_ne_zero,?_,?_⟩
  · calc
      size A ≤ ∑ _ : Fin (Poly.width r d), ∑ _ : Fin (Poly.width r d), (2+h)^b :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hb h B hB i j
      _ = _ := by simp [pow_two,mul_assoc]
  intro j
  rw [one_smul]
  funext i
  rw [coefficient_entry,← he]
  exact Poly.map_entry B i j (Int.castRingHom R)

end MatrixRows

end
end ZilberPink.DyadicOrbit
