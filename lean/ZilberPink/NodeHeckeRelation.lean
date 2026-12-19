import ZilberPink.NodeHeckeSheet
import ZilberPink.NodeHeckeCongruence
import ZilberPink.CMHeckeValues

/-!
# Symmetry and divided differences of Hecke correspondences

The adjugate reverses a correspondence of positive determinant.
The divided difference of the modular product at two integral
parameters has an integral value at every integral J.
-/

namespace ZilberPink.Legendre.CM.Node

open Function Set Filter
open scoped Topology
noncomputable section

variable {N : ℕ} (hN : 0 < N) {a b z : ℂ}
private theorem frac_adjugate {A : MatZ} {w : ℂ} (ha : 0 < A.det) (hw : 0 < w.im) :
    frac A.adjugate (frac A w) = w := by
  rw [← frac_mul _ ha hw,Matrix.adjugate_mul]
  have hn : (A.det : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simp [frac,row,hn,mul_comm]

include hN

theorem correspondence_symm (h : Correspondence N a b) : Correspondence N b a := by
  obtain ⟨w,hw,hx,A,hA,hy⟩ := h
  have ha : 0 < A.det := by rw [hA]; exact_mod_cast hN
  refine ⟨frac A w,frac_pos ha hw,hy,A.adjugate,?_,?_⟩
  · rw [Matrix.det_adjugate,hA]
    simp
  rw [frac_adjugate ha hw]
  exact hx

theorem difference_integral (ha : a ∈ O) (hb : b ∈ O) (hz : 0 < z.im) (hi : Delta.J z ∈ O) :
    (heckeProduct N a z - heckeProduct N b z) / (a-b) ∈ O := by
  by_cases he : a = b
  · simp [he]
  have hh (A : Rep N) : Congruent N (a-b) (fun z => a-Delta.J (frac A.mat z))
      (fun z => b-Delta.J (frac A.mat z)) := by
    have hj := (repSheet hN A).laurent_J
    refine ⟨(Laurent.const ha).sub hj hN,(Laurent.const hb).sub hj hN,?_⟩
    simpa only [sub_sub_sub_cancel_right,div_self (sub_ne_zero.mpr he)] using (Laurent.const (N:=N) O.one_mem)
  exact (Congruent.prod hh hN Finset.univ).integral hN (modular_heckeProduct hN a) (modular_heckeProduct hN b) hz hi

theorem product_vanishes (hz : 0 < z.im) (A : MatZ) (hA : A.det=N) :
    heckeProduct N (Delta.J (frac A z)) z = 0 := by
  obtain ⟨B,g,hg⟩ := Rep.exists_of_det hN A hA
  unfold heckeProduct
  refine Finset.prod_eq_zero (Finset.mem_univ B) ?_
  rw [hg,Delta.modular_J.frac_mul g (B.det_pos hN) hz,sub_self]

theorem elliptic_product (h : Correspondence N a b) (ha : a ∈ O) (hb : b ∈ O) :
    ∃ z : ℂ, 0 < z.im ∧ Delta.J z + 768 = a ∧ ∃ t ∈ O, heckeProduct N 960 z = (1728-b)*t := by
  obtain ⟨z,hz,hx,A,hA,hy⟩ := h
  have hx' : Delta.J z ∈ O := by rw [← hx] at ha; simpa using O.sub_mem ha (O.natCast_mem 768)
  have hy' : Delta.J (frac A z) ∈ O := by rw [← hy] at hb; simpa using O.sub_mem hb (O.natCast_mem 768)
  have he := product_vanishes hN hz A hA
  refine ⟨z,hz,hx,?_⟩
  by_cases hm : Delta.J (frac A z) = 960
  · exact ⟨0,O.zero_mem,by rw [← hm,he,mul_zero]⟩
  have hi := difference_integral hN (O.natCast_mem 960) hy' hz hx'
  rw [he,sub_zero] at hi
  refine ⟨_,hi,?_⟩
  rw [show 1728-b = 960-Delta.J (frac A z) by rw [← hy]; ring]
  exact (mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hm))).symm

end
end ZilberPink.Legendre.CM.Node
