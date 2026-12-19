import ZilberPink.YASubstitution
import ZilberPink.YAReduction
import Mathlib.Data.Matrix.Block

/-!
# The divided difference representation

Two integral representations agreeing modulo `2^n` give a single
integral representation in doubled rank. Its upper right block is
their divided difference. Reduction of this representation modulo
four recovers the extra two digits required for the squaring step.
-/

namespace ZilberPink.Trace
open Matrix
noncomputable section

variable {F W H D Γ : Type*} [Group F] [TopologicalSpace F] [Group W]
  [Fintype D] [DecidableEq D] [Group Γ]

abbrev FourBlocks (D : Type*) := Matrix (D ⊕ D) (D ⊕ D) (ZMod (2^2))

theorem divided_blocks {X Y : F →* Matrix D D ℤ_[2]} (hx : Continuous X) (hy : Continuous Y)
    {n : ℕ} (h : ∀ a, (red n).mapMatrix (X a) = (red n).mapMatrix (Y a)) :
    ∃ (K : F → Matrix D D ℤ_[2]) (ρ : F →* FourBlocks D), Continuous ρ ∧
      ∀ a, (2 : ℤ_[2])^n • K a = Y a-X a ∧
        ρ a = (red 2).mapMatrix (fromBlocks (X a) (K a) 0 (Y a)) := by
  choose K hK using fun a => exists_divided_matrix (h a)
  have hcont : Continuous K := by
    apply continuous_matrix
    intro i j
    apply continuous_divided n
    exact ((hy.sub hx).matrix_elem i j).congr fun a => congrArg (fun B => B i j) (hK a).symm
  have h₀ : Function.Injective (fun A : Matrix D D ℤ_[2] => (2 : ℤ_[2])^n • A) := by
    intro A B he
    ext i j
    exact mul_left_cancel₀ (pow_ne_zero n two_ne_zero) (congrArg (fun T => T i j) he)
  have hk₁ : K 1 = 0 := by
    apply h₀
    simp [hK]
  have hkmul (a b : F) : K (a*b) = X a * K b + K a * Y b := by
    apply h₀
    dsimp only
    rw [smul_add, ← mul_smul_comm, ← smul_mul_assoc, hK, hK, hK, map_mul, map_mul,
      mul_sub, sub_mul]
    abel
  let T : F →* Matrix (D ⊕ D) (D ⊕ D) ℤ_[2] :=
    { toFun := fun a => fromBlocks (X a) (K a) 0 (Y a)
      map_one' := by simp [hk₁]
      map_mul' := fun a b => by simp [hkmul, fromBlocks_multiply] }
  have hT : Continuous T := hx.matrix_fromBlocks hcont continuous_const hy
  exact ⟨K,(red 2).mapMatrix.toMonoidHom.comp T, hT.matrix_map (continuous_red 2),
    fun a => ⟨hK a,rfl⟩⟩

variable {α : Γ →* MulAut F} {ha : ∀ g, Continuous (α g)} {g : Γ}

theorem fixed_mod_four (hg : g ∈ substitutionKernel α ha (FourBlocks D))
    (X : F →* Matrix D D ℤ_[2]) (hx : Continuous X) (a : F) :
    (red 2).mapMatrix (X (α g⁻¹ a)) = (red 2).mapMatrix (X a) := by
  obtain ⟨K,ρ,hρ,h⟩ := divided_blocks hx hx (n := 0) (fun _ => rfl)
  have he := fixed_of_mem_substitutionKernel α ha hg ρ hρ a
  rw [(h _).2, (h _).2] at he
  ext i j
  exact congrArg (fun B => B (.inl i) (.inl j)) he

theorem fixed_difference (hg : g ∈ substitutionKernel α ha (FourBlocks D))
    {X Y : F →* Matrix D D ℤ_[2]} (hx : Continuous X) (hy : Continuous Y)
    {n : ℕ} (h : ∀ a, (red n).mapMatrix (X a) = (red n).mapMatrix (Y a)) (a : F) :
    (red (n+2)).mapMatrix (Y (α g⁻¹ a) - X (α g⁻¹ a)) =
      (red (n+2)).mapMatrix (Y a - X a) := by
  obtain ⟨K,ρ,hρ,hK⟩ := divided_blocks hx hy h
  have he := fixed_of_mem_substitutionKernel α ha hg ρ hρ a
  rw [(hK _).2, (hK _).2] at he
  rw [← (hK _).1, ← (hK _).1]
  apply scaled_matrix_red
  ext i j
  exact congrArg (fun B => B (.inl i) (.inr j)) he

end
end ZilberPink.Trace
