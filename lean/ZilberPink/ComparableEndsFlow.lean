import ZilberPink.ComparableEndsGrading

/-! # First-order expansion of a multivariable twist modulo lower weights -/

namespace ZilberPink.Coordinates.JointCusp.Grading

open Matrix WeightEstimate NormedSpace
open scoped Matrix.Norms.Frobenius

variable {r k : ℕ} {w j p : ℤ} {a : Fin r → ℤ}
    {N : Fin k → Mat r} {M B : Mat r} {D : Chains M} (h : Grading D w a B N) {v u : Vec r}

include h

theorem first_order {z : Vec k} (hv : (generator N z).mulVec v ∈ D.level j) :
    (action N z).mulVec v - v - (generator N z).mulVec v ∈ D.level (j-2) := by
  let A := generator N z
  obtain ⟨n,hn⟩ := nilpotent_generator h.logs.commute h.logs.nilp z
  have hp (m : ℕ) : (A^(m+2)).mulVec v ∈ D.level (j-2) := by
    induction m with
    | zero =>
      rw [zero_add,pow_two,← mulVec_mulVec]
      exact h.lower_weight z hv
    | succ m ih =>
      rw [show m+1+2 = (m+2)+1 by omega,pow_succ',← mulVec_mulVec]
      exact h.lower_weight z (D.level_mono (by omega) ih)
  have he : action N z = ∑ i ∈ Finset.range (n+2), (i.factorial:ℂ)⁻¹ • A^i := by
    change exp A = _
    rw [exp_eq_tsum ℂ]
    apply tsum_eq_sum
    intro i hi
    rw [pow_eq_zero_of_le (by simp only [Finset.mem_range,not_lt] at hi; omega : n ≤ i) hn,smul_zero]
  change (action N z).mulVec v - v - A.mulVec v ∈ D.level (j-2)
  rw [he,show n+2 = (n+1)+1 by omega,Finset.sum_range_succ',Finset.sum_range_succ']
  simp only [zero_add,Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,inv_one,pow_zero,pow_one,one_smul,
    add_mulVec,one_mulVec,add_sub_cancel_right,sum_mulVec,smul_mulVec]
  exact (D.level _).sum_mem fun i _ => (D.level _).smul_mem _ (hp i)

theorem difference {z : Vec k} (hv : (generator N z).mulVec v ∈ D.level j) :
    (action N z).mulVec v - v ∈ D.level j := by
  have ht := (D.level j).add_mem (D.level_mono (show j-2 ≤ j by omega) (h.first_order hv)) hv
  simpa only [sub_add_cancel] using ht

theorem linearize {z b : Vec k} (hu : u-v ∈ D.level j) (hv : (generator N z).mulVec v ∈ D.level j) :
    (action N (b+z)).mulVec u - (action N b).mulVec v - (u-v+(generator N z).mulVec v) ∈ D.level (j-2) := by
  have hd := h.difference (h.lower_weight (b+z) hu)
  have he := h.difference (h.lower_weight b (h.difference hv))
  have hh := (D.level _).add_mem hd ((D.level _).add_mem he (h.first_order hv))
  rw [mulVec_sub,mulVec_sub,mulVec_mulVec,← action_add h.logs.commute] at hh
  convert hh using 1
  abel

theorem transferred {b z : Vec k} (hv : (action N b).mulVec v ∈ stepSpace a B p ⊔ D.level j)
    (hz : (generator N z).mulVec v ∈ D.level j) :
    (generator N z).mulVec v ∈ stepSpace a B (p-1) ⊔ D.level (j-1) := by
  let S := stepSpace a B (p-1) ⊔ D.level (j-1)
  have hl : D.level (j-2) ≤ S := (D.level_mono (by omega)).trans le_sup_right
  have ht : (generator N z).mulVec ((action N b).mulVec v) ∈ S := by
    obtain ⟨s,hs,t,ht,he⟩ := Submodule.mem_sup.mp hv
    rw [← he,mulVec_add]
    exact S.add_mem (Submodule.mem_sup_left (h.lower_step z hs)) (hl (h.lower_weight z ht))
  rw [mulVec_mulVec,(h.logs.commutes z b).eq,← mulVec_mulVec] at ht
  have hh := S.sub_mem ht (hl (h.difference (h.lower_weight b hz)))
  simpa only [sub_sub_cancel] using hh

end ZilberPink.Coordinates.JointCusp.Grading
