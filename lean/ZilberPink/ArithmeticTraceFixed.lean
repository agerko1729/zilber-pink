import ZilberPink.ArithmeticTraceKernel

/-!
# A fixed open kernel detects finiteness of the entire trace orbit
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

open ProjectiveModel Arithmetic Trace

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Type} [Group Γ]
    (α : Γ →* MulAut (M.LoopCompletion z)) (ha : ∀ g, Continuous (α g))

include hs in
theorem traceKernel_fixes {R : ℕ} (hr : r ≤ R)
    (hf : (traceOrbit α (matrixTrace (V.dyadicPi z))).Finite)
    {g : Γ} (hg : g ∈ traceKernel α ha R) (y : M.LoopCompletion z) :
    matrixTrace (V.dyadicPi z) (α g y) = matrixTrace (V.dyadicPi z) y := by
  classical
  by_cases h₀ : r = 0
  · subst r
    simp [matrixTrace,Matrix.trace]
  obtain ⟨D⟩ := V.squareSpan_smooth hs z
  obtain ⟨B,i,_,hi⟩ := D.exists_orderBasis_first (Nat.pos_of_ne_zero h₀)
  obtain ⟨S,hS,hs'⟩ := Group.fg_iff.mp (M.fundamental_fg hs (M.point z))
  letI := hs'.fintype
  have hu : Subgroup.closure (range (Subtype.val : S → M.Loops z)) = ⊤ := by simpa using hS
  obtain ⟨T,P,x,_,_,he,hi',_,_,hc,_,h⟩ := D.exists_rectangle_criterion B hi _ hu α ha
  let j : Fin (R*R+1) := ⟨D.s,Nat.lt_succ_of_le (D.rank_le_square.trans (Nat.mul_le_mul hr hr))⟩
  have hk : g ∈ P.kernel := by
    simp only [Markings.kernel,he]
    exact (iInf_le (fun k : Fin (R*R+1) => substitutionKernel α ha (FourBlocks (Fin k.val))) j) hg
  let k : P.kernel := ⟨g⁻¹, P.kernel.inv_mem hk⟩
  have hχ := (P.coefficient_smul k x y).symm
  rw [h.mp hf k,hi',hc,he] at hχ
  change dyadicCharacter _ (α (g⁻¹)⁻¹ y) = _ at hχ
  rw [inv_inv] at hχ
  change (dyadic _ _).trace = (dyadic _ _).trace
  rw [trace_dyadic,trace_dyadic,hχ]

end Variation

end
end ZilberPink.Coordinates
