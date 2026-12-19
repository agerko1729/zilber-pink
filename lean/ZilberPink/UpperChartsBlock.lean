import ZilberPink.ArithmeticPatch
import ZilberPink.MTDirectSum

/-!
# Arithmetic patches on a direct sum in a common marking
-/

namespace ZilberPink.Coordinates

open HodgeSum Filter
open scoped Topology
noncomputable section

variable {r s d n : ℕ} {w : Vec d → Vec n} {A C : Vec d → Mat r} {B D : Vec d → Mat s}

theorem RegularOverAlgebraics.block (hA : ∀ i j, RegularOverAlgebraics w (fun t => A t i j))
    (hB : ∀ i j, RegularOverAlgebraics w (fun t => B t i j)) (i j : Fin (r+s)) :
    RegularOverAlgebraics w (fun t => HodgeSum.block (A t) (B t) i j) := by
  have hz : RegularOverAlgebraics w (fun _ => 0) := by
    simpa using RegularOverAlgebraics.polynomial (z := w) 0
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [block_ll,block_lr,block_rl,block_rr]
  · exact hA _ _
  · exact hz
  · exact hz
  · exact hB _ _

private theorem derivative_block (t v : Vec d) :
    derivativeAt (fun y => block (A y) (B y)) t v = block (derivativeAt A t v) (derivativeAt B t v) := by
  ext i j
  change fderiv ℂ (fun y => block (A y) (B y) i j) t v = _
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [block_ll,block_lr,block_rl,block_rr,fderiv_const_apply,ContinuousLinearMap.zero_apply] <;> rfl

private theorem sum_block (v : Vec n) (U : Fin n → Mat r) (V : Fin n → Mat s) :
    (∑ k, v k • block (U k) (V k)) = block (∑ k, v k • U k) (∑ k, v k • V k) := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [Matrix.sum_apply,Matrix.smul_apply]

def BaseDeRham.block (P : BaseDeRham w A C) (Q : BaseDeRham w B D) :
    BaseDeRham w (fun t => HodgeSum.block (A t) (B t)) (fun t => HodgeSum.block (C t) (D t)) where
  Γ t k := HodgeSum.block (P.Γ t k) (Q.Γ t k)
  flagRegular i j := by
    simp only [block_mul]
    exact RegularOverAlgebraics.block P.flagRegular Q.flagRegular i j
  connectionRegular k := RegularOverAlgebraics.block (P.connectionRegular k) (Q.connectionRegular k)
  horizontal := by
    filter_upwards [P.horizontal,Q.horizontal] with t hp hq v
    rw [derivative_block,hp v,hq v,sum_block,block_mul]
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp

namespace Variation.ArithmeticPatch

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s} {x : X} {L : M.ImmersedPlot (whole X) x d}

def directSum (P : V.ArithmeticPatch L) (Q : W.ArithmeticPatch L) (he : V.weight = W.weight) (h : P.i = Q.i) :
    (V.directSum W he).ArithmeticPatch L where
  i := P.i
  mem := ⟨P.mem,h.symm ▸ Q.mem⟩
  S t := block (P.S t) (Q.S t)
  frame := P.frame.block (show HorizontalFrame W.label (W.H P.i ∘ L.g) Q.S by rw [h];exact Q.frame)
  c t := block (P.c t) (Q.c t)
  analytic i j := by
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [block_ll,block_lr,block_rl,block_rr]
    · exact P.analytic _ _
    · exact analyticAt_const
    · exact analyticAt_const
    · exact Q.analytic _ _
  invertible := by rw [block_det];exact mul_ne_zero P.invertible Q.invertible
  deRham := P.deRham.block Q.deRham

end Variation.ArithmeticPatch
end
end ZilberPink.Coordinates
