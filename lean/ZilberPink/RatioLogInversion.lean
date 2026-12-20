import ZilberPink.RatioLogCell
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Inversion of a complete grid by two Vandermonde systems
-/

namespace ZilberPink.RatioLog

open NumberField
open scoped NumberField
noncomputable section

variable {K : Type} [Field K] [CharZero K] {L : ℕ} {α β : K} {c : Grid L → ℤ}

theorem table_injective (hα : Function.Injective (fun s : ℕ => α^s))
    (h : ∀ s < L, ∀ r < L, table α β c s r = 0) : c = 0 := by
  let v := fun (r : Fin L) (j : Fin L) => ∑ i : Fin L, (c (i,j):K)*(freq β (i,j))^r.val
  have hv (r : Fin L) : v r = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (f:=fun j : Fin L => α^j.val)
      (fun _ _ hh => Fin.ext (hα hh))
    intro s
    have he := h _ s.isLt _ r.isLt
    rw [table,Fintype.sum_prod_type,Finset.sum_comm] at he
    simpa only [v,Finset.sum_mul,cell,← pow_mul,Nat.mul_comm s.val,mul_assoc] using he
  have hh (j : Fin L) : (fun i : Fin L => (c (i,j):K)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (f:=fun i : Fin L => freq β (i,j))
    · intro p q he
      exact Fin.ext (Nat.cast_injective (add_right_cancel he))
    exact fun r => congrFun (hv r) j
  funext i
  exact Int.cast_eq_zero.mp (congrFun (hh i.2) i.1)

end
end ZilberPink.RatioLog
