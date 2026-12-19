import ZilberPink.ACWSharp

/-!
# Commutators with the grading of the Hodge circle
-/

namespace ZilberPink.Coordinates.SplitLimit

open Matrix WeightEstimate Set
open scoped ComplexOrder

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B N Y : Mat r}

theorem entries_sharp_band (hB : B.det ≠ 0) (T : Mat r) (i j : Fin r)
    (h : a i+1 < a j ∨ a j+1 < a i → entries B T i j = 0) :
    entries B (sharp w a B T) i j = if a i = a j then -entries B T i j else entries B T i j := by
  apply mul_left_cancel₀ (factor_ne w (a i))
  rw [entries_sharp hB]
  split_ifs with he
  · rw [he]; ring
  by_cases h' : a i+1 < a j ∨ a j+1 < a i
  · rw [h h']; ring
  have hh : a i = a j+1 ∨ a j = a i+1 := by omega
  rcases hh with hh|hh <;> rw [hh,factor_succ] <;> ring

namespace Relations

variable (h : Relations w a Q B N Y)
include h

private theorem off_band (i j : Fin r) (hh : a i+1 < a j ∨ a j+1 < a i) :
    entries B N i j = 0 ∧ entries B Y i j = 0 := by
  rcases hh with hh|hh
  · obtain ⟨hy,hn⟩ := h.below (show a i < a j by omega)
    exact ⟨hn hh,by rw [hy,hn hh,mul_zero]⟩
  obtain ⟨hy,hn⟩ := h.above (show a j < a i by omega)
  exact ⟨hn hh,by rw [hy,hn hh,mul_zero]⟩

theorem grade_n :
    (2*Complex.I) • comm (grade w a B) N = Y + sharp w a B Y := by
  apply entries_injective h.pol.basis
  ext i j
  simp only [entries_add,entries_smul,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,entries_grade_comm h.pol.basis]
  rw [entries_sharp_band h.pol.basis Y i j (fun ht => (h.off_band i j ht).2)]
  split_ifs with he
  · rw [he]; ring
  by_cases hh : a i+1 < a j ∨ a j+1 < a i
  · rw [(h.off_band i j hh).1,(h.off_band i j hh).2]; ring
  rcases lt_or_gt_of_ne he with ht | ht
  · rw [(h.below ht).1,show a j = a i+1 by omega]
    push_cast
    ring
  rw [(h.above ht).1,show a i = a j+1 by omega]
  push_cast
  ring

theorem grade_y :
    comm (grade w a B) Y = (2*Complex.I) • (N + sharp w a B N) := by
  apply entries_injective h.pol.basis
  ext i j
  simp only [entries_add,entries_smul,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,entries_grade_comm h.pol.basis]
  rw [entries_sharp_band h.pol.basis N i j (fun ht => (h.off_band i j ht).1)]
  split_ifs with he
  · rw [he]; ring
  by_cases hh : a i+1 < a j ∨ a j+1 < a i
  · rw [(h.off_band i j hh).1,(h.off_band i j hh).2]; ring
  rcases lt_or_gt_of_ne he with ht | ht
  · rw [(h.below ht).1,show a j = a i+1 by omega]
    push_cast
    ring
  rw [(h.above ht).1,show a i = a j+1 by omega]
  push_cast
  ring

end Relations

end
end ZilberPink.Coordinates.SplitLimit
