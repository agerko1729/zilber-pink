import ZilberPink.MTBlock
import ZilberPink.PointCentralizer

/-!
# Interchanging two summands through a rational isomorphism
-/

namespace ZilberPink.Coordinates.PeriodSymmetry

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open HodgeSum
variable (e : RationalChange r) (v : Vec (r+r))

def exchangeMatrix : Mat (r+r) :=
  Fin.append (fun i => Fin.append 0 (e.l i)) (fun i => Fin.append (e.v i) 0)

@[simp] theorem exchange_left : left ((exchangeMatrix e).mulVec v) = e.l.mulVec (right v) := by
  ext i
  simp only [exchangeMatrix,left,right,Matrix.mulVec,dotProduct,Function.comp_apply,Fin.sum_univ_add,
    Fin.append_left,Fin.append_right,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add]

@[simp] theorem exchange_right : right ((exchangeMatrix e).mulVec v) = e.v.mulVec (left v) := by
  ext i
  simp only [exchangeMatrix,left,right,Matrix.mulVec,dotProduct,Function.comp_apply,Fin.sum_univ_add,
    Fin.append_left,Fin.append_right,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]

theorem exchange_twice : exchangeMatrix e * exchangeMatrix e = 1 := by
  have h (v : Vec (r+r)) : (exchangeMatrix e * exchangeMatrix e).mulVec v = (1:Mat (r+r)).mulVec v := by
    rw [← mulVec_mulVec,one_mulVec]
    apply ext_vec
    · rw [exchange_left,exchange_right,mulVec_mulVec,e.lv,one_mulVec]
    rw [exchange_right,exchange_left,mulVec_mulVec,e.vl,one_mulVec]
  ext i j
  simpa only [mulVec_single_one,col_apply] using congrFun (h (Pi.single j 1)) i

theorem exchange_entries (P : ℂ → Prop) (h : P 0) (hl : ∀ i j, P (e.l i j)) (hv : ∀ i j, P (e.v i j)) :
    ∀ i j, P (exchangeMatrix e i j) := by
  intro i j
  refine Fin.addCases ?_ ?_ i <;> intro t <;> refine Fin.addCases ?_ ?_ j <;> intro s
  all_goals simp only [exchangeMatrix,Fin.append_left,Fin.append_right,Pi.zero_apply,hl,hv,h]

def exchange : RationalChange (r+r) where
  l := exchangeMatrix e
  v := exchangeMatrix e
  lv := exchange_twice e
  vl := exchange_twice e
  l_rat := exchange_entries e (fun z => ∃ t : ℚ, (t:ℂ) = z) ⟨0,by simp⟩ e.l_rat e.v_rat
  v_rat := exchange_entries e (fun z => ∃ t : ℚ, (t:ℂ) = z) ⟨0,by simp⟩ e.l_rat e.v_rat
end
end ZilberPink.Coordinates.PeriodSymmetry
