import ZilberPink.NeatMarkerAxes
import ZilberPink.NeatMarkerShears
import ZilberPink.RealGroupOrbit

/-! An independent elliptic factor contains the full special linear group. -/

namespace ZilberPink.Legendre.NeatMarker

open Coordinates HodgeSum NormedSpace
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {G : Set (Mat (2+r))}

def FreeAxis (G : Set (Mat (2+r))) : Prop := block E (0 : Mat r) ∈ lie G ∧ block F (0 : Mat r) ∈ lie G

private theorem exp_square {s : ℕ} (A : Mat s) (ha : A^2 = 0) : exp A = 1 + A := by
  rw [exp_eq_tsum ℂ]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  intro i hi
  rw [pow_eq_zero_of_le (le_of_not_gt (mt Finset.mem_range.mpr hi)) ha,smul_zero]

private theorem exp_axis (T : Mat 2) (h : T*T = 0) (t : ℂ) :
    exp (t • block T (0 : Mat r)) = block (1 + t • T) 1 := by
  have hz : block (0 : Mat 2) (0 : Mat r) = 0 := by
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp
  rw [exp_square _ (by rw [pow_two,smul_mul_assoc,mul_smul_comm,block_mul,h,zero_mul,hz,smul_zero,smul_zero]),
    ← block_one (r:=2) (s:=r) (R:=ℂ)]
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp

private theorem exp_E (t : ℂ) : exp (t • block E (0 : Mat r)) = block (shear t) 1 := by
  rw [exp_axis E (by ext i j; fin_cases i <;> fin_cases j <;> simp [E,Matrix.mul_apply,Fin.sum_univ_two])]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E,shear]

private theorem exp_F (t : ℂ) : exp (t • block F (0 : Mat r)) = block (lower t) 1 := by
  rw [exp_axis F (by ext i j; fin_cases i <;> fin_cases j <;> simp [F,Matrix.mul_apply,Fin.sum_univ_two])]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [F,lower]

theorem FreeAxis.mem (h : FreeAxis G) (hG : RationalGroup G) (A : Mat 2) (ha : A.det = 1) :
    block A (1 : Mat r) ∈ G := by
  refine of_shears {T | block T (1 : Mat r) ∈ G} (RingHom.id ℂ) ?_ ?_ ?_ A ha rfl
  · intro T ht U hu
    simpa only [block_mul,mul_one,Set.mem_setOf_eq] using hG.mul_mem _ ht _ hu
  · intro t _
    change block (shear t) 1 ∈ G
    rw [← exp_E]
    exact hG.exp_mem ((lieSpace hG).smul_mem t h.1)
  intro t _
  change block (lower t) 1 ∈ G
  rw [← exp_F]
  exact hG.exp_mem ((lieSpace hG).smul_mem t h.2)

private theorem real_axis (T : Mat 2) (h : T.map (starRingEnd ℂ) = T)
    {t : ℂ} (ht : (starRingEnd ℂ) t = t) :
    (t • block T (0 : Mat r)).map (starRingEnd ℂ) = t • block T 0 := by
  have he (i j) : (starRingEnd ℂ) (T i j) = T i j := congrFun (congrFun h i) j
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [ht,he]

theorem FreeAxis.real (h : FreeAxis G) (hG : RationalGroup G) (A : Mat 2) (ha : A.det = 1)
    (hr : A.map (starRingEnd ℂ) = A) : block A (1 : Mat r) ∈ realIdentityGroup G := by
  refine of_shears {T | block T (1 : Mat r) ∈ realIdentityGroup G} (starRingEnd ℂ) ?_ ?_ ?_ A ha hr
  · intro T ht U hu
    simpa only [block_mul,mul_one,Set.mem_setOf_eq] using hG.mul_mem_realIdentityGroup ht hu
  · intro t ht
    change block (shear t) 1 ∈ realIdentityGroup G
    rw [← exp_E]
    refine hG.exp_mem_realIdentityGroup ⟨(lieSpace hG).smul_mem t h.1,real_axis E ?_ ht⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E]
  intro t ht
  change block (lower t) 1 ∈ realIdentityGroup G
  rw [← exp_F]
  refine hG.exp_mem_realIdentityGroup ⟨(lieSpace hG).smul_mem t h.2,real_axis F ?_ ht⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [F]

end
end ZilberPink.Legendre.NeatMarker
