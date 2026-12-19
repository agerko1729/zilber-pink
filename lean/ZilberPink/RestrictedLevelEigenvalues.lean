import ZilberPink.ACNPeriodic
import ZilberPink.HodgeProductMatrix

/-! Products of eigenvalues at a principal integral level, allowing matrices of different sizes. -/

namespace ZilberPink.PrincipalLevel

open Coordinates Coordinates.HodgeProduct
noncomputable section

def Realized (l : ℕ) (z : ℂ) : Prop :=
  ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ), AtLevel l A ∧
    ∃ v : Vec r, v ≠ 0 ∧ (cast ℂ A).mulVec v = z • v

namespace Realized
variable {l : ℕ} {z w : ℂ}

theorem one (l : ℕ) : Realized l 1 := by
  refine ⟨1,1,map_one _,1,one_ne_zero,?_⟩
  rw [map_one,Matrix.one_mulVec,one_smul]

private theorem cast_box {K : Type} [CommRing K] {r s : ℕ}
    (A : Matrix (Fin r) (Fin r) ℤ) (B : Matrix (Fin s) (Fin s) ℤ) :
    cast K (box A B) = box (cast K A) (cast K B) := box_map A B _

theorem mul (hz : Realized l z) (hw : Realized l w) : Realized l (z*w) := by
  obtain ⟨r,A,hA,u,hu,heu⟩ := hz
  obtain ⟨s,B,hB,v,hv,hev⟩ := hw
  let q : Vec (r*s) := fun i => u (finProdFinEquiv.symm i).1 * v (finProdFinEquiv.symm i).2
  have hq (i : Fin r) (j : Fin s) : q (Segre.index i j) = u i * v j := by
    simp only [q,Segre.index,Equiv.symm_apply_apply]
  refine ⟨r*s,box A B,?_,q,?_,?_⟩
  · rw [AtLevel,cast_box,hA,hB,box_one]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
    intro h
    exact mul_ne_zero hi hj ((hq i j).symm.trans (congrFun h _))
  rw [cast_box]
  funext k
  obtain ⟨i,j,rfl⟩ := exists_index k
  change ∑ t, box (cast ℂ A) (cast ℂ B) (Segre.index i j) t * q t = z*w*q (Segre.index i j)
  rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  change ∑ a, ∑ b, box (cast ℂ A) (cast ℂ B) (Segre.index i j) (Segre.index a b) *
    q (Segre.index a b) = _
  simp only [box_index,hq]
  calc
    _ = ((cast ℂ A).mulVec u) i * ((cast ℂ B).mulVec v) j := by
      simp only [Matrix.mulVec,dotProduct,Finset.sum_mul]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_mul_mul_comm _ _ _ _
    _ = _ := by rw [heu,hev]; exact mul_mul_mul_comm _ _ _ _

theorem eq_one (hz : Realized l z) (hl : l = 3 ∨ l = 4) {k : ℕ} (hk : 0 < k) (he : z^k = 1) :
    z = 1 := by
  obtain ⟨r,A,hA,v,hv,ha⟩ := hz
  have h (n : ℕ) : (cast ℂ (A^n)).mulVec v = z^n • v := by
    induction n with
    | zero => rw [pow_zero,map_one,Matrix.one_mulVec,pow_zero,one_smul]
    | succ n ih =>
      rw [pow_succ',map_mul,← Matrix.mulVec_mulVec,ih,Matrix.mulVec_smul,ha,smul_smul,pow_succ]
  have heq := hA.fixed hl hk ((h k).trans (by rw [he,one_smul]))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  exact mul_right_cancel₀ hi ((congrFun (ha.symm.trans heq) i).trans (one_mul _).symm)

end Realized
end
end ZilberPink.PrincipalLevel
