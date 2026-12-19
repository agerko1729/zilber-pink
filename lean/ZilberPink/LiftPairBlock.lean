import ZilberPink.MTDirectSum
import ZilberPink.JointCuspPencils

/-! # The direct sum of two horizontal pencils of the same weight -/

namespace ZilberPink.Coordinates.JointCusp

open HodgeSum
open scoped Matrix.Norms.Elementwise

variable {k d r s : ℕ} {w : ℤ} {a : Fin r → ℤ} {b : Fin s → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {R : Matrix (Fin s) (Fin s) ℚ}
    {H : Vec k × Vec d → Mat r} {K : Vec k × Vec d → Mat s}
    {T : Fin k → Mat r} {U : Fin k → Mat s}

theorem Pencils.block (h : Pencils w a Q H T) (g : Pencils w b R K U) :
    Pencils w (Fin.append a b) (HodgeSum.block Q R)
      (fun x => HodgeSum.block (H x) (K x)) (fun i => HodgeSum.block (T i) (U i)) where
  marked x hx := by
    have h₁ := h.marked x hx
    have h₂ := g.marked x hx
    refine ⟨h₁.1.block h₂.1,fun q hq he => ?_⟩
    obtain ⟨F,hF⟩ := h₁.2 q hq he
    obtain ⟨G,hG⟩ := h₂.2 q hq he
    exact ⟨fun t => HodgeSum.block (F t) (G t), hF.block hG⟩
  shift x hx i := by rw [h.shift x hx i,g.shift x hx i,block_mul]
  real i := by rw [block_map,h.real i,g.real i]
  isometry i u v := by
    simp only [pairing_block,left_mulVec,right_mulVec,h.isometry,g.isometry]

end ZilberPink.Coordinates.JointCusp
