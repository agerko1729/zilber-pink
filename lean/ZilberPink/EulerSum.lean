import ZilberPink.EulerDerivative
import ZilberPink.ACXRealization
import ZilberPink.MTDirectSum

/-!
# Direct sums in a global differential system
-/

namespace ZilberPink.Fuchsian

open Set Filter Coordinates AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open HodgeSum

namespace Realization

variable {P : Finset ℂ} {r s : ℕ} {V : Variation (model P) r} {W : Variation (model P) s}
    {A : ℂ → Mat r} {B : ℂ → Mat s}
    (C : Realization V A) (D : Realization W B) (hw : V.weight = W.weight)

def directSum : Realization (V.directSum W hw) (fun z => block (A z) (B z)) where
  C x z := block (C.C x z) (D.C x z)
  det x := by rw [block_det]; exact mul_ne_zero (C.det x) (D.det x)
  equation x := by
    rw [block_mul]
    apply hasDerivAt_mat
    intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp only [block_ll,block_lr,block_rl,block_rr]
    · exact hasDerivAt_entry (C.equation x) _ _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_entry (D.equation x) _ _
  overlap x := by
    refine ((C.overlap x).and (D.overlap x)).mono fun y h hy => ?_
    change _ * (block (V.change y x y) (W.change y x y)).map (Int.castRingHom ℂ) = _
    rw [block_map,block_mul]
    exact congrArg₂ block (h.1 hy.1) (h.2 hy.2)

theorem filtration_step (x : Space P) (p : ℤ) :
    C.filtration x p = step V.label (C.C x (coord x) * V.H x x) p := (columnSpace_mul ..).symm

theorem directSum_standard (x : Space P) (p : ℤ)
    (hl : C.filtration x p = step V.label 1 p) (hr : D.filtration x p = step W.label 1 p) :
    (C.directSum D hw).filtration x p = step (V.directSum W hw).label 1 p := by
  rw [filtration_step] at hl hr ⊢
  change step (Fin.append V.label W.label) (block (C.C x _) (D.C x _) * block (V.H x x) (W.H x x)) p =
    step (Fin.append V.label W.label) 1 p
  rw [block_mul,← block_one (r := r) (s := s) (R := ℂ)]
  ext v
  rw [mem_step,mem_step,hl,hr]

end Realization
end
end ZilberPink.Fuchsian
