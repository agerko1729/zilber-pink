import ZilberPink.NeatMarkerAxes
import ZilberPink.FFAxes
import ZilberPink.MTSurjective
import ZilberPink.Similitude

/-! Lifting the old group to the joint group with a prescribed elliptic determinant. -/

namespace ZilberPink.Legendre.NeatMarker

open Coordinates HodgeSum UpperCharts
noncomputable section

variable {r : ℕ} {a : Fin r → ℤ} {B : Mat r} {z : ℂ} {Q : Matrix (Fin r) (Fin r) ℚ}

private theorem block_transpose (T : Mat 2) (A : Mat r) :
    (block T A).transpose = block T.transpose A.transpose := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp

theorem form_entry (T : Mat 2) : (T.transpose * form.map (algebraMap ℚ ℂ) * T) 1 0 = T.det := by
  simp [Matrix.mul_apply,Fin.sum_univ_two,form,Matrix.det_fin_two]
  ring

theorem lifts {A : Mat r} (hB : Polarized 1 a Q B) (hz : 0 < z.im) (hA : A ∈ pointGroup 1 a B) :
    ∃ T : Mat 2, block T A ∈ joint a B z ∧ T.det ≠ 0 ∧
      A.transpose * Q.map (algebraMap ℚ ℂ) * A = T.det • Q.map (algebraMap ℚ ℂ) := by
  have hf := (polarized hz).block hB
  have hL : (projLeft 2 r).Compatible 1 (Fin.append label a) (block (splitting z) B) label (splitting z) := by
    intro t _
    rw [torus_block _ _ _ (polarized hz).basis hB.basis]
    exact project_left _ _
  have hR : (projRight 2 r).Compatible 1 (Fin.append label a) (block (splitting z) B) a B := by
    intro t _
    rw [torus_block _ _ _ (polarized hz).basis hB.basis]
    exact project_right _ _
  obtain ⟨X,hX,hx⟩ := hR.surjOn_pointGroup hf.basis hB.basis hA
  let T := (projLeft 2 r).l X
  have he : X = block T A := by
    rw [← hx]
    exact eq_block_of_respects (hL.respects_pointGroup hf.basis hX) (hR.respects_pointGroup hf.basis hX)
  rw [he] at hX
  obtain ⟨_,c,hc,h⟩ := pointGroup_le_similitudeGroup hf hX
  rw [block_transpose,block_map,block_mul,block_mul] at h
  have ht : T.det = c := by
    have hh := congrFun (congrFun h (Fin.castAdd r 1)) (Fin.castAdd r 0)
    simp only [Matrix.smul_apply,block_ll,form_entry] at hh
    simpa [form] using hh
  refine ⟨T,hX,ht.symm ▸ hc,?_⟩
  rw [ht]
  ext i j
  simpa only [Matrix.smul_apply,block_rr] using congrFun (congrFun h (Fin.natAdd 2 i)) (Fin.natAdd 2 j)

end
end ZilberPink.Legendre.NeatMarker
