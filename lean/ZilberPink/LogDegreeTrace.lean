import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.Complex.Polynomial.Basic
import ZilberPink.PlaneBundle

/-!
# Traces of residues on coordinate subspaces

Only the real parts of eigenvalues are controlled. The
matrices need not be diagonalizable.
-/

namespace ZilberPink.Coordinates.LogDegree

open Matrix
noncomputable section
variable {r : ℕ} {R : Mat r}

def Strip (R : Mat r) : Prop :=
  ∀ (v : Vec r) (c : ℂ), v ≠ 0 → R.mulVec v = c • v → |c.re| ≤ 1

theorem Strip.conjugate (h : Strip R) {K : Mat r} (hk : K.det ≠ 0) : Strip (K⁻¹*R*K) := by
  have hn := isUnit_iff_ne_zero.mpr hk
  intro v c hv he
  have hi : K.mulVec v ≠ 0 := by
    intro hz
    have hh := congrArg K⁻¹.mulVec hz
    rw [mulVec_mulVec,nonsing_inv_mul _ hn,one_mulVec,mulVec_zero] at hh
    exact hv hh
  refine h _ c hi ?_
  have hh := congrArg K.mulVec he
  rw [mulVec_mulVec,mul_assoc,mul_nonsing_inv_cancel_left _ _ hn,mulVec_smul] at hh
  rwa [mulVec_mulVec]

private theorem sum_bound (s : Multiset ℂ) (h : ∀ c ∈ s, |c.re| ≤ 1) : |s.sum.re| ≤ (s.card:ℝ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one,Complex.add_re,add_comm (s.card:ℝ)]
    exact (abs_add_le ..).trans (add_le_add (h a (Multiset.mem_cons_self ..))
      (ih fun b hb => h b (Multiset.mem_cons_of_mem hb)))

theorem Strip.trace (h : Strip R) : |R.trace.re| ≤ (r:ℝ) := by
  have hb (a : ℂ) (ha : a ∈ R.charpoly.roots) : |a.re| ≤ 1 := by
    have he : Module.End.HasEigenvalue R.mulVecLin a := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_mulVecLin]
      exact Polynomial.isRoot_of_mem_roots ha
    obtain ⟨v,hv⟩ := he.exists_hasEigenvector
    exact h v a hv.2 hv.apply_eq_smul
  rw [trace_eq_sum_roots_charpoly]
  simpa only [← (IsAlgClosed.splits R.charpoly).natDegree_eq_card_roots,charpoly_natDegree_eq_dim,
    Fintype.card_fin] using sum_bound _ hb

theorem Strip.partial_trace (h : Strip R) (S : Finset (Fin r))
    (hs : ∀ i ∉ S, ∀ j ∈ S, R i j = 0) : |(∑ j ∈ S, R j j).re| ≤ (r:ℝ) := by
  let M : Mat r := fun i j => if i ∈ S then R i j else 0
  have hM : Strip M := by
    intro v c hv he
    by_cases hc : c = 0
    · simp [hc]
    have hz (i) (hi : i ∉ S) : v i = 0 := by
      have hh := congrFun he i
      simp only [mulVec,dotProduct,M,if_neg hi,zero_mul,Finset.sum_const_zero,Pi.smul_apply,smul_eq_mul] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left hc
    refine h v c hv ?_
    rw [← he]
    ext i
    by_cases hi : i ∈ S
    · simp only [mulVec,dotProduct,M,if_pos hi]
    simp only [mulVec,dotProduct,M,if_neg hi,zero_mul,Finset.sum_const_zero]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ S
    · rw [hs i hi j hj,zero_mul]
    · rw [hz j hj,mul_zero]
  have ht : M.trace = ∑ j ∈ S, R j j := by
    change (∑ j, if j ∈ S then R j j else 0) = _
    simp
  rw [← ht]
  exact hM.trace

end
end ZilberPink.Coordinates.LogDegree
