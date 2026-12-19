import ZilberPink.CauchyGateMatrix
import ZilberPink.CauchyGateBlocks

namespace ZilberPink.CauchyGate

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I] {M : ℝ}

private theorem unit_bound : ‖(1 : Matrix I I ℂ)‖ ≤ 1 := by
  simpa using (Matrix.permMatrix_l2_opNorm_le (𝕜 := ℂ) (1 : Equiv.Perm I))

theorem norm_list {X : Type*} {a : X → Matrix I I ℂ} (hm : 1 ≤ M)
    (s : List X) (h : ∀ i ∈ s, ‖a i‖ ≤ M) : ‖(s.map a).prod‖ ≤ M^s.length := by
  induction s with
  | nil => simpa using (unit_bound (I := I))
  | cons i s ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul (h i (List.mem_cons_self ..))
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj)) (norm_nonneg _) (zero_le_one.trans hm))

theorem norm_gate {A B : Matrix I I ℂ} (hm : 1 ≤ M) (ha : ‖A‖ ≤ M) (hb : ‖B‖ ≤ M) :
    ‖gate A B‖ ≤ 8*M^3 ∧ ‖(gate A B)⁻¹‖ ≤ 8*M^3 := by
  have hp := zero_le_one.trans hm
  have h2 (C D : Matrix I I ℂ) (hc : ‖C‖ ≤ M) (hd : ‖D‖ ≤ M) : ‖C*D‖ ≤ M^2 := by
    rw [pow_two]
    exact (norm_mul_le _ _).trans (mul_le_mul hc hd (norm_nonneg _) hp)
  have h3 : ‖A*B*A‖ ≤ M^3 := by
    rw [pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul (h2 A B ha hb) ha (norm_nonneg _) (sq_nonneg _))
  have h11 : ‖A+A-A*B*A‖ ≤ M+M+M^3 := (norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add ha ha)) h3)
  have h12 : ‖A*B-1‖ ≤ M^2+1 := (norm_sub_le _ _).trans (add_le_add (h2 A B ha hb) unit_bound)
  have h21 : ‖1-B*A‖ ≤ 1+M^2 := (norm_sub_le _ _).trans (add_le_add unit_bound (h2 B A hb ha))
  have hs : M ≤ M^3 := by simpa using pow_le_pow_right₀ hm (by decide : 1 ≤ 3)
  have ht : M^2 ≤ M^3 := pow_le_pow_right₀ hm (by decide : 2 ≤ 3)
  rw [inv_gate,gate]
  constructor <;> refine (norm_blocks _ _ _ _).trans ?_ <;> linarith

end
end ZilberPink.CauchyGate
