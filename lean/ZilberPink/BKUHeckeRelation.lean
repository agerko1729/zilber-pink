import ZilberPink.ASBlock
import ZilberPink.ACLFlag
import ZilberPink.EARecover
import ZilberPink.CMHeightGrade
import ZilberPink.MovingTestOpposite
import ZilberPink.MTDirectProjection
import ZilberPink.CopyOrbit

/-!
# Matching two filtrations and testing the diagonal grading
-/

namespace ZilberPink.Coordinates.ReturnLocus

open Function Set Filter
open scoped Topology
noncomputable section

open HodgeSum

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {B C : Mat r} (e : RationalChange r)

theorem intertwines (hb : Polarized w a Q B) (hc : Polarized w a Q C)
    (h : ∀ p, step a (e.l * B) p = step a C p) (z : ℂ) :
    Commute (torusOperator w (Fin.append a a) (block C B) z) (homBlock e.v) := by
  have hp := e.piece_image_of_step hb hc (fun p => (columnSpace_mul ..).symm.trans (h p))
  have he := e.act_torusOperator (w:=w) hb.basis hc.basis hp z
  change _ * homBlock e.v = homBlock e.v * _
  rw [torus_block _ _ _ hc.basis hb.basis,block_mul_homBlock,homBlock_mul_block,←he]
  simp only [RationalChange.act,←mul_assoc,e.vl,one_mul]

theorem fixes_of_commute_grade (hb : B.det ≠ 0)
    (h : Commute (homBlock e.v) (grade w (Fin.append a a) (block B B))) :
    ∀ p, step a (e.l * B) p = step a B p := by
  have he := h.eq
  rw [Legendre.CM.grade_block _ _ _ hb hb,homBlock_mul_block,block_mul_homBlock] at he
  let T := grade w a B
  have hv : e.v*T = T*e.v := homMap_injective he
  have hl : e.l*T = T*e.l := by
    calc
      e.l*T = e.l*(T*e.v)*e.l := by rw [mul_assoc,mul_assoc,e.vl,mul_one]
      _ = T*e.l := by rw [←hv,←mul_assoc,e.lv,one_mul]
  have hf := EndHodge.parabolic_of_commute_grade hb e.l hl
  intro p
  have hs : stepSpace a (e.l * B) p ≤ stepSpace a B p := by
    change step a (e.l * B) p ⊆ step a B p
    rw [show step a (e.l * B) p = e.l.mulVec '' step a B p from columnSpace_mul ..]
    exact image_subset_iff.mpr (hf p)
  have hd : (e.l*B).det ≠ 0 := by rw [Matrix.det_mul];exact mul_ne_zero e.det_left_ne_zero hb
  exact congrArg (fun S : Submodule ℂ (Vec r) => (S : Set (Vec r)))
    (Submodule.eq_of_le_of_finrank_eq hs (WeightEstimate.finrank_step_eq a p hd hb))

end
end ZilberPink.Coordinates.ReturnLocus
