import ZilberPink.AAISpaces

/-!
# Polarization on a finite direct sum
-/

namespace ZilberPink.Coordinates.DirectImage

open Segre

variable {q r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Fin q → Block r ℚ} {B : Fin q → Mat r}

@[simp] theorem slot_star (v : Vec (q*r)) (i : Fin q) : slot (star v) i = star (slot v i) := rfl

theorem polarized_diag (h : ∀ i, Polarized w a (Q i) (B i)) :
    Polarized w (labels a q) (diag Q) (diag B) where
  basis := diag_det_ne fun i => (h i).basis
  nondegenerate := diag_det_ne fun i => (h i).nondegenerate
  parity x y := by
    obtain ⟨i,c,rfl⟩ := all_index x
    obtain ⟨j,d,rfl⟩ := all_index y
    by_cases he : i = j
    · subst j
      simpa only [diag_apply, if_true] using (h i).parity c d
    simp only [diag_apply, if_neg he, if_neg (Ne.symm he), mul_zero]
  realForm p v hv := by
    rw [mem_piece] at hv ⊢
    exact fun i => (h i).realForm _ _ (hv i)
  orthogonal p s v u hv hu he := by
    rw [mem_piece] at hv hu
    rw [pairing_diag]
    exact Finset.sum_eq_zero fun i _ => (h i).orthogonal _ _ _ _ (hv i) (hu i) he
  positive p v hv hn := by
    rw [mem_piece] at hv
    rw [pairing_diag, Finset.mul_sum, Complex.re_sum]
    simp only [slot_star]
    obtain ⟨j,hj⟩ : ∃ i, slot v i ≠ 0 := by
      by_contra! ht
      exact hn (slot_ext ht)
    refine Finset.sum_pos' (fun i _ => ?_) ⟨j,Finset.mem_univ _,(h j).positive p _ (hv j) hj⟩
    by_cases ht : slot v i = 0
    · simp [ht, pairing]
    exact ((h i).positive p _ (hv i) ht).le

end ZilberPink.Coordinates.DirectImage
