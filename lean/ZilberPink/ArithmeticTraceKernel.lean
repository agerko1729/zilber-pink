import ZilberPink.AAIPi
import ZilberPink.AAMCharacter
import ZilberPink.AAFSquare
import ZilberPink.AACAlphabet

/-!
# Uniform trace rigidity for finite orbits
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Arithmetic Trace

namespace Variation.SquareSpan

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {hs : M.Smooth} (D : V.SquareSpan z hs)

theorem rank_le_square : D.s ≤ r * r := by
  rw [← D.finrank_loopOrder]
  let φ := (V.loopOrder z).val.toLinearMap
  have h : Injective φ := Subtype.val_injective
  simpa only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] using
    LinearMap.finrank_le_finrank_of_injective h

end Variation.SquareSpan

namespace ProjectiveModel

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {z : X} {Γ : Type} [Group Γ] (α : Γ →* MulAut (M.LoopCompletion z)) (ha : ∀ g, Continuous (α g))

/-- The simultaneous substitution kernel at modulus four for all possible order ranks. -/
def traceKernel (R : ℕ) : Subgroup Γ :=
  ⨅ i : Fin (R*R+1), substitutionKernel α ha (FourBlocks (Fin i.val))

theorem isOpen_traceKernel [TopologicalSpace Γ] [IsTopologicalGroup Γ] (hs : M.Smooth)
    (hc : ∀ y, Continuous (fun g => α g y)) (R : ℕ) : IsOpen (traceKernel α ha R : Set Γ) := by
  obtain ⟨S,hS,hf⟩ := Group.fg_iff.mp (M.fundamental_fg hs (M.point z))
  haveI := hf.to_subtype
  have h : Subgroup.closure (range (Subtype.val : S → M.Loops z)) = ⊤ := by simpa using hS
  rw [traceKernel,Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite fun _ => isOpen_substitutionKernel α ha (eta _) (dense_eta _) _ h
    (fun i => (hc _).comp continuous_inv)

end ProjectiveModel

end
end ZilberPink.Coordinates
