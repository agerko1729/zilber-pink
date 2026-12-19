import ZilberPink.MXFrame
import ZilberPink.EADerivative
import ZilberPink.FrameClosure

/-!
# Simultaneous two-sided multiplication in the blocks

Using entries of the inverse of the whole matrix gives a
regular extension to GL even if a diagonal block is singular.
-/

namespace ZilberPink.Coordinates.JointFrame

open HodgeSum

variable {r s u v : ℕ}

def pair : {r u : ℕ} → JointFrame r u → Mat r → Mat r → Mat u
  | _, _, .single .. => EndHodge.pair
  | _, _, .plus L R => fun A B =>
    block (L.pair (firstMat A) (firstMat B)) (R.pair (secondMat A) (secondMat B))

theorem pair_block (L : JointFrame r u) (R : JointFrame s v) (A C : Mat r) (B D : Mat s) :
    (L.plus R).pair (block A B) (block C D) = block (L.pair A C) (R.pair B D) := by
  simp only [pair, firstMat_block, secondMat_block]

variable (J : JointFrame r u)

theorem pair_entry (i j : Fin u) :
    (∀ A B, J.pair A B i j = 0) ∨
      ∃ a b c d, ∀ A B, J.pair A B i j = A a b * B c d := by
  induction J with
  | single =>
    obtain ⟨a, d, rfl⟩ := EndHodge.exists_index i
    obtain ⟨b, c, rfl⟩ := EndHodge.exists_index j
    exact Or.inr ⟨a, b, c, d, fun _ _ => EndHodge.pair_index ..⟩
  | @plus r s u v L R hl hr =>
    induction i using Fin.addCases <;> induction j using Fin.addCases
    · rename_i i j
      rcases hl i j with h | ⟨a, b, c, d, h⟩
      · exact Or.inl fun _ _ => (block_ll _ _ _ _).trans (h _ _)
      · exact Or.inr ⟨Fin.castAdd s a, Fin.castAdd s b, Fin.castAdd s c, Fin.castAdd s d,
          fun _ _ => (block_ll _ _ _ _).trans (h _ _)⟩
    · exact Or.inl fun _ _ => block_lr _ _ _ _
    · exact Or.inl fun _ _ => block_rl _ _ _ _
    · rename_i i j
      rcases hr i j with h | ⟨a, b, c, d, h⟩
      · exact Or.inl fun _ _ => (block_rr _ _ _ _).trans (h _ _)
      · exact Or.inr ⟨Fin.natAdd r a, Fin.natAdd r b, Fin.natAdd r c, Fin.natAdd r d,
          fun _ _ => (block_rr _ _ _ _).trans (h _ _)⟩

theorem pair_map (σ : ℂ ≃+* ℂ) (A B : Mat r) :
    J.pair (A.map σ) (B.map σ) = (J.pair A B).map σ := by
  ext i j
  rcases J.pair_entry i j with h | ⟨a, b, c, d, h⟩ <;> simp [h]

noncomputable def pairLinear : Mat r →ₗ[ℂ] Mat r →ₗ[ℂ] Mat u := by
  refine LinearMap.mk₂ ℂ J.pair ?_ ?_ ?_ ?_
  all_goals
    intro x y z
    ext i j
    rcases J.pair_entry i j with h | ⟨a, b, c, d, h⟩
    · simp [h]
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h]
      ring

noncomputable def action (A : Mat r) : Mat u := J.pair A A⁻¹

theorem action_regular (i j : Fin u) : FrameRegular (fun A => J.action A i j) := by
  rcases J.pair_entry i j with h | ⟨a, b, c, d, h⟩
  · simp only [action, h]
    exact FrameRegular.const 0
  · simp only [action, h]
    exact (FrameRegular.entry a b).mul (FrameRegular.inv_entry c d)

end ZilberPink.Coordinates.JointFrame
