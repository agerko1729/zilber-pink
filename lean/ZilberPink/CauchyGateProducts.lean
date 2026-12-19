import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic

namespace ZilberPink.CauchyGate

open Set Function Filter
open scoped Topology
noncomputable section

open scoped Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Error measured against the contraction `P`, with scale `t`.
The factor `M` multiplies under composition. -/
structure Approx (t M : ℝ) (P A : Matrix I I ℂ) : Prop where
  nonneg : 0 ≤ t
  le_one : t ≤ 1
  one_le : 1 ≤ M
  norm_le : ‖P‖ ≤ 1
  error : ‖A - P‖ ≤ (M-1)*t

namespace Approx
variable {t M N : ℝ} {P Q A B : Matrix I I ℂ}

theorem mono (h : Approx t M P A) (hle : M ≤ N) : Approx t N P A :=
  ⟨h.nonneg,h.le_one,h.one_le.trans hle,h.norm_le,
    h.error.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right hle 1) h.nonneg)⟩

theorem refl (ht : 0 ≤ t) (hu : t ≤ 1) (hP : ‖P‖ ≤ 1) : Approx t 1 P P :=
  ⟨ht,hu,le_rfl,hP,by simp⟩

theorem bound (h : Approx t M P A) : ‖A‖ ≤ 1 + (M-1)*t := by
  have he := norm_sub_norm_le A P
  linarith [h.norm_le,h.error]

theorem bound_le (h : Approx t M P A) : ‖A‖ ≤ M :=
  h.bound.trans (by linarith [mul_le_of_le_one_right (sub_nonneg.mpr h.one_le) h.le_one])

theorem mul (h : Approx t M P A) (k : Approx t N Q B) : Approx t (M*N) (P*Q) (A*B) := by
  refine ⟨h.nonneg,h.le_one,one_le_mul_of_one_le_of_one_le h.one_le k.one_le,?_,?_⟩
  · exact (norm_mul_le P Q).trans ((mul_le_of_le_one_right (norm_nonneg _) k.norm_le).trans h.norm_le)
  · rw [show A*B-P*Q = A*(B-Q)+(A-P)*Q by rw [mul_sub,sub_mul]; abel]
    calc
      _ ≤ ‖A‖*‖B-Q‖ + ‖A-P‖*‖Q‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ M*((N-1)*t) + (M-1)*t :=
        add_le_add (mul_le_mul h.bound_le k.error (norm_nonneg _) (zero_le_one.trans h.one_le))
          ((mul_le_of_le_one_right (norm_nonneg _) k.norm_le).trans h.error)
      _ = _ := by ring

theorem list {X : Type*} {p a : X → Matrix I I ℂ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (s : List X) (h : ∀ i ∈ s, Approx t M (p i) (a i)) :
    Approx t (M^s.length) (s.map p).prod (s.map a).prod := by
  induction s with
  | nil =>
    have h1 : ‖(1 : Matrix I I ℂ)‖ ≤ 1 := by
      simpa using (Matrix.permMatrix_l2_opNorm_le (𝕜 := ℂ) (1 : Equiv.Perm I))
    simpa using refl ht hu h1
  | cons i s ih =>
    have hk := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simpa only [List.length_cons,pow_succ',List.map_cons,List.prod_cons] using
      (h i (List.mem_cons_self ..)).mul hk

end Approx
end
end ZilberPink.CauchyGate
