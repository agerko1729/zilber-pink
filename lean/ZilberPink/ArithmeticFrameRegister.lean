import ZilberPink.ArithmeticFrameOperator
import ZilberPink.ArithmeticFrameFamily
import ZilberPink.ArithmeticFrameExistence

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section


open RiemannCover MonoidAlgebra
open scoped Matrix.Norms.L2Operator
namespace Frame
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {G : Type} [Group G]
    {D : Deck M G} {h : M.IsArithmetic} (A : Frame D h)

theorem representation {R : Type*} [_root_.Ring R] [Algebra ℂ R] (ρ : G →* R) (g : G) (x : M.Ω) :
    let F := lift ℂ R G ρ
    F (A.inverse x) * F (A.value x) = 1 ∧ F (A.value x) * F (A.inverse x) = 1 ∧
      F (A.value (D.act g x)) = ρ g * F (A.value x) := by
  dsimp only
  rw [← map_mul,← map_mul,A.left,A.right,map_one,A.action,map_mul]
  simp

variable [Finite G] [ConnectedSpace M.Ω]

/-- The same constant works for both directions, every finite permutation
register, every multiplicity, and every lift of a parameter in T. -/
theorem bounded_registers {T : Set ℂ} (hT : IsCompact T) (ht : T ⊆ PathCover.punctured P) :
    ∃ C : ℝ, ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I) (x : M.Ω),
      (M.π x).val ∈ T → ‖permute ℂ ρ (A.value x)‖ ≤ C ∧ ‖permute ℂ ρ (A.inverse x)‖ ≤ C := by
  letI := Fintype.ofFinite G
  obtain ⟨B,hB⟩ := A.bounded_over hT ht
  refine ⟨∑ _g : G, B,fun I _ _ ρ x hx => ?_⟩
  exact ⟨(norm_permute_le ρ _).trans (Finset.sum_le_sum fun g _ => hB (true,g) x hx),
    (norm_permute_le ρ _).trans (Finset.sum_le_sum fun g _ => hB (false,g) x hx)⟩

end Frame
end
end ZilberPink.ArithmeticFrame
