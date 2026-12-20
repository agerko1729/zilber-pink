import ZilberPink.CuspBranchesLower
import ZilberPink.CMBadFibers

/-!
# Axis factors with finite singular-modulus limits

Off a bounded set of discriminants the relative cost of dividing
by such a polynomial is bounded by a polynomial in the discriminant.
-/

namespace ZilberPink.Legendre.CuspBranches

open Filter CM Delta Set CuspBalance
open scoped Topology
noncomputable section

open Polynomial AtInfinity

def Axis (P : Polynomial ℂ) : Prop := P ≠ 0 ∧ ∀ x, P.eval x = 0 → x ∈ jInvariant '' exceptional

theorem axis_one : Axis 1 := by simp [Axis]

variable {P : Polynomial ℂ}

theorem Axis.map (h : Axis P) (σ : ℂ ≃+* ℂ) : Axis (P.map σ.toRingHom) := by
  refine ⟨Polynomial.map_ne_zero h.1,fun x hx => ?_⟩
  obtain ⟨y,rfl⟩ := σ.surjective x
  rw [eval_twist,map_eq_zero] at hx
  obtain ⟨t,ht,rfl⟩ := h.2 _ hx
  exact ⟨σ t,exceptional_stable ht σ,(map_jInvariant σ _).symm⟩

theorem Axis.bound (h : Axis P) :
    ∃ (B : ℕ) (A : ℝ), 0 < A ∧ ∀ (x : ℂ), x ∈ exceptional → ∀ n : ℕ, B < discIndex x → discIndex x ≤ n →
      size (jInvariant x)^P.natDegree ≤ A*(n:ℝ)^(6*P.natDegree)*‖P.eval (jInvariant x)‖ := by
  have hh : {x ∈ exceptional | P.eval (jInvariant x) = 0}.Finite :=
    finite_preimage (finite_setOf_isRoot h.1)
  obtain ⟨B,hB⟩ := (hh.image discIndex).bddAbove
  have hr : ∀ v ∈ P.roots, v ∈ jInvariant '' exceptional := fun _ hv => h.2 _ (isRoot_of_mem_roots hv)
  obtain ⟨A,hA,ha⟩ := j_ratio_bound 1 P (by simp) hr
  obtain ⟨C,hC,hc⟩ := j_ratio_bound (X^P.natDegree) P (by simp) hr
  refine ⟨B,max A C,hA.trans_le (le_max_left ..),fun x hx n hlt hle => ?_⟩
  have hn : P.eval (jInvariant x) ≠ 0 := fun he => hlt.not_ge (hB ⟨x,⟨hx,he⟩,rfl⟩)
  have hk := pow_le_pow_left₀ (show (0:ℝ) ≤ discIndex x by positivity) (Nat.cast_le.mpr hle) (6*P.natDegree)
  have hp (p : Polynomial ℂ) (a : ℝ) (hl : a ≤ max A C)
      (hh : ‖p.eval (jInvariant x) / P.eval (jInvariant x)‖ ≤ a*(discIndex x:ℝ)^(6*P.natDegree)) :
      ‖p.eval (jInvariant x)‖ ≤ max A C*(n:ℝ)^(6*P.natDegree)*‖P.eval (jInvariant x)‖ := by
    rw [norm_div] at hh
    apply (div_le_iff₀ (norm_pos_iff.mpr hn)).mp
    exact hh.trans (mul_le_mul hl hk (by positivity) (hA.le.trans (le_max_left ..)))
  unfold size
  rcases le_total 1 ‖jInvariant x‖ with hl | hl
  · rw [max_eq_right hl]
    simpa only [eval_X_pow,norm_pow] using hp _ _ (le_max_right ..) (hc (mem_discIndex hx))
  rw [max_eq_left hl,one_pow]
  simpa only [eval_one,norm_one] using hp _ _ (le_max_left ..) (ha (mem_discIndex hx))

end
end ZilberPink.Legendre.CuspBranches
