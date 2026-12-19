import ZilberPink.GramLeakBlockNorm

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix FrameTaylor
open ArithmeticFrame (permute permute_sum)
open scoped Matrix.Norms.L2Operator
variable {I G : Type} [Fintype I] [DecidableEq I] [Group G] [Fintype G] [DecidableEq G]

/-- The regular register reads all group-algebra coefficients on
one column. -/
theorem regular_read (f : MonoidAlgebra ℂ G) (g : G) :
    permute ℂ (MulAction.toPermHom G G) f g 1 = f.coeff g := by
  rw [permute_sum,Matrix.sum_apply]
  simp [MulAction.toPermHom,inv_mul_eq_one]

omit [DecidableEq G] in
theorem relative_permute (ρ : G →* Equiv.Perm I) (f : MonoidAlgebra ℂ G) (X Y : Frame I) :
    relative (permute ℂ ρ f) X Y = ∑ g, f.coeff g • relative ((ρ g)⁻¹.permMatrix ℂ) X Y := by
  simp [relative,permute_sum,Finset.mul_sum,Finset.sum_mul]

/-- No factor of the dimension of the permutation register occurs. -/
theorem regular_bound {d l : ℕ} (F : Matrix (Fin d) (Fin l) (MonoidAlgebra ℂ G))
    (ρ : G →* Equiv.Perm I) (X Y : Frame I) {B : ℝ}
    (hB : ∀ g, ‖relative ((ρ g)⁻¹.permMatrix ℂ) X Y‖ ≤ B) :
    ‖relative (operator ρ F) (copies l X) (copies d Y)‖ ≤
      (2:ℝ)^(d+l) * (Fintype.card G * (‖operator (MulAction.toPermHom G G) F‖ * B)) := by
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB 1)
  let T := operator (MulAction.toPermHom G G) F
  refine norm_blocks (by positivity) fun a b => ?_
  rw [block_relative]
  change ‖relative (permute ℂ ρ (F a b)) X Y‖ ≤ _
  rw [relative_permute]
  calc
    _ ≤ ∑ g, ‖(F a b).coeff g • relative ((ρ g)⁻¹.permMatrix ℂ) X Y‖ := norm_sum_le _ _
    _ ≤ ∑ _ : G, ‖T‖ * B := Finset.sum_le_sum fun g _ => by
      rw [norm_smul,← regular_read]
      exact mul_le_mul (entry_bound T (a,g) (b,1)) (hB g) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [T]

end
end ZilberPink.GramLeak
