import ZilberPink.MHComponents
import ZilberPink.LocalLieExp

/-!
# A finite coset bound from Lie inclusion

Exponential coordinates put a neighborhood of the
identity of the first group in the second. The left
coset is then locally constant on the first group.
-/

namespace ZilberPink.Coordinates.RationalGroup

open Set Filter
open scoped Topology Matrix.Norms.Frobenius

variable {r : ℕ} {G H : Set (Mat r)} (hG : RationalGroup G) (hH : RationalGroup H)
    (hl : lie G ⊆ lie H)

include hG hH hl

theorem finite_cosets_of_lie :
    ((fun A => (fun T => A * T) '' H) '' G).Finite := by
  obtain ⟨L, _, _, he⟩ := hG.exists_local_exp
  have hn : ∀ᶠ A in 𝓝 (1 : Mat r), A ∈ G → A ∈ H := by
    filter_upwards [he] with A ha h
    rw [← ha h]
    exact hH.exp_mem (hl (L A).property)
  apply hG.finite_image_of_locally_constant
  intro A ha
  obtain ⟨C,hc,h₁,h₂⟩ := hG.inverse_mem A ha
  have ht : Tendsto (fun B => C * B) (𝓝 A) (𝓝 1) :=
    h₂ ▸ (continuous_const.mul continuous_id).tendsto A
  filter_upwards [ht.eventually hn] with B hb hB
  have hu : C * B ∈ H := hb (hG.mul_mem _ hc _ hB)
  obtain ⟨T,hT,h₃,_⟩ := hH.inverse_mem _ hu
  have hy : A * (C * B) = B := by rw [← mul_assoc, h₁, one_mul]
  have hx : B * T = A := by rw [← hy, mul_assoc, h₃, mul_one]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨X,hX,rfl⟩
    exact ⟨(C * B) * X, hH.mul_mem _ hu _ hX, by dsimp; rw [← mul_assoc, hy]⟩
  · rintro _ ⟨X,hX,rfl⟩
    exact ⟨T * X, hH.mul_mem _ hT _ hX, by dsimp; rw [← mul_assoc, hx]⟩

theorem exists_coset_bound : ∃ k : ℕ, ∀ A B : Fin k → Mat r,
    (∀ i, A i ∈ G) → (∀ i, B i * A i = 1) →
    ∃ i j, i ≠ j ∧ B i * A j ∈ H ∧ B j * A i ∈ H := by
  let U := fun A : Mat r => (fun T => A * T) '' H
  let S := U '' G
  letI : Fintype S := (hG.finite_cosets_of_lie hH hl).fintype
  refine ⟨Fintype.card S + 1, fun A B ha hb => ?_⟩
  let a := fun i => (⟨U (A i), A i, ha i, rfl⟩ : S)
  have ne : ¬ Function.Injective a := by
    intro hi
    have := Fintype.card_le_of_injective a hi
    rw [Fintype.card_fin] at this
    exact (Nat.not_succ_le_self (Fintype.card S)) this
  obtain ⟨i,j,he,hij⟩ := Function.not_injective_iff.mp ne
  have hh (u v) (h : a u = a v) : B u * A v ∈ H := by
    have hc : A v ∈ (a v).val := ⟨1,hH.one_mem,mul_one _⟩
    rw [← h] at hc
    obtain ⟨T,hT,hv⟩ := hc
    change A u * T = A v at hv
    rwa [← hv, ← mul_assoc, hb, one_mul]
  exact ⟨i,j,hij,hh i j he,hh j i he.symm⟩

end ZilberPink.Coordinates.RationalGroup
