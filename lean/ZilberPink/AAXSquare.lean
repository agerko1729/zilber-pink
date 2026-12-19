import ZilberPink.LocalLieExp

/-!
# Square roots and invariant lines

Near the identity any line stabilized by the square of a
matrix is stabilized by the matrix. The neighborhood is
independent of the line. Apply the Sylvester operator to
the alternating product of the vector and its image.
-/

namespace ZilberPink.Coordinates.Tensor

open Filter NormedSpace
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem sylvester {T D : Matrix ι ι ℂ}
    (h : ‖1-T‖ + ‖1-T.transpose‖ < 2) (hd : T*D + D*T.transpose = 0) : D = 0 := by
  have he : (2 : ℂ) • D = (1-T)*D + D*(1-T.transpose) := by
    rw [two_smul,sub_mul,mul_sub,one_mul,mul_one,sub_add_sub_comm,hd,sub_zero]
  have h' : 2 * ‖D‖ ≤ (‖1-T‖ + ‖1-T.transpose‖) * ‖D‖ := by
    calc
      _ = ‖(2 : ℂ) • D‖ := by rw [norm_smul]; norm_num
      _ = ‖(1-T)*D + D*(1-T.transpose)‖ := congrArg norm he
      _ ≤ ‖(1-T)*D‖ + ‖D*(1-T.transpose)‖ := norm_add_le _ _
      _ ≤ ‖1-T‖ * ‖D‖ + ‖D‖ * ‖1-T.transpose‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = _ := by ring
  by_contra hn
  exact (mul_lt_mul_of_pos_right h (norm_pos_iff.mpr hn)).not_ge h'

theorem eventually_square_line :
    ∀ᶠ T in 𝓝 (1 : Matrix ι ι ℂ), ∀ (v : ι → ℂ) (c : ℂ), v ≠ 0 → c ≠ 0 →
      (T*T).mulVec v = c • v → ∃ a : ℂ, a ≠ 0 ∧ T.mulVec v = a • v := by
  have h : Continuous (fun T : Matrix ι ι ℂ => ‖1-T‖ + ‖1-T.transpose‖) := by fun_prop
  filter_upwards [h.continuousAt.eventually_lt continuousAt_const
    (show ‖1-(1 : Matrix ι ι ℂ)‖ + ‖1-(1 : Matrix ι ι ℂ).transpose‖ < 2 by simp)] with T ht v c hv hc he
  let w := T.mulVec v
  have hw : T.mulVec w = c • v := (Matrix.mulVec_mulVec v T T).trans he
  let D := Matrix.vecMulVec w v - Matrix.vecMulVec v w
  have hd : T*D + D*T.transpose = 0 := by
    simp only [D,mul_sub,sub_mul,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMul_transpose,hw]
    ext i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,
      Matrix.zero_apply,w]
    ring
  have hz := sylvester ht hd
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  have ha : w = (w j / v j) • v := by
    funext i
    have hh := congrFun (congrFun hz i) j
    change w i * v j - v i * w j = 0 at hh
    change w i = w j / v j * v i
    rw [div_mul_eq_mul_div,eq_div_iff hj,mul_comm (w j)]
    exact sub_eq_zero.mp hh
  refine ⟨_,?_,ha⟩
  intro h₀
  rw [h₀,zero_smul] at ha
  rw [ha,Matrix.mulVec_zero] at hw
  exact smul_ne_zero hc hv hw.symm

end
end ZilberPink.Coordinates.Tensor
