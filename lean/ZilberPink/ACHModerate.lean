import ZilberPink.ACHFlag
import ZilberPink.ACHTestBound
import ZilberPink.ACALog
import ZilberPink.ACAFrame

/-!
# Extending an untwisted flag under polynomial growth
-/

namespace ZilberPink.Coordinates

open Matrix Filter
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ}

namespace LogPolynomial

theorem Form.polynomial_bound {f : ℂ → ℂ → ℂ} (h : Form f) :
    ∃ C N : ℕ, ∀ᶠ t in 𝓝 (0:ℂ), ∀ z : ℂ, 1 ≤ ‖z‖ → ‖f t z‖ ≤ C * ‖z‖^N := by
  obtain ⟨p,hp⟩ := h
  let b : ℂ → Fin (p.natDegree+1) → ℂ := fun t i => (p.coeff i).val t
  have ha : AnalyticAt ℂ b 0 := analyticAt_pi_iff.mpr fun i => (p.coeff i).property
  have hw (u z : ℂ) : f u z = ∑ i, b u i * z ^ (i : ℕ) := by
    rw [← hp]
    change Polynomial.eval₂ _ z p = _
    rw [Polynomial.eval₂_eq_sum_range,← Fin.sum_univ_eq_sum_range]
    rfl
  obtain ⟨D,hD⟩ := exists_nat_gt ‖b 0‖
  refine ⟨(p.natDegree+1)*D,p.natDegree,?_⟩
  filter_upwards [ha.continuousAt.norm.eventually (gt_mem_nhds hD)] with t ht z hz
  rw [hw]
  calc
    _ ≤ ∑ i, ‖b t i * z ^ (i : ℕ)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin (p.natDegree+1), (D:ℝ) * ‖z‖^p.natDegree := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul,norm_pow]
      exact mul_le_mul ((norm_le_pi_norm (b t) i).trans ht.le)
        (pow_le_pow_right₀ hz (Nat.lt_succ_iff.mp i.isLt)) (by positivity) (by positivity)
    _ = _ := by simp [mul_assoc]

theorem Frame.polynomial_bound {F : ℂ → ℂ → Mat r} (h : Frame F) :
    ∃ C N : ℕ, ∀ᶠ t in 𝓝 (0:ℂ), ∀ z : ℂ, 1 ≤ ‖z‖ → ∀ i j, ‖F t z i j‖ ≤ C * ‖z‖^N := by
  choose C N hb using fun p : Fin r × Fin r => (h p.1 p.2).polynomial_bound
  refine ⟨Finset.univ.sup C,Finset.univ.sup N,?_⟩
  filter_upwards [eventually_all.mpr hb] with t ht z hz i j
  exact (ht (i,j) z hz).trans (mul_le_mul (Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ (i,j))))
    (pow_le_pow_right₀ hz (Finset.le_sup (Finset.mem_univ (i,j)))) (by positivity) (by positivity))

end LogPolynomial

namespace HodgeMinors

variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H U : ℂ → Mat r}

theorem flag_extension {L : ℂ → ℂ} (hL : LogPolynomial.Growth (𝓝[≠] (0:ℂ)) id L)
    (h : ∀ᶠ t in 𝓝[≠] (0:ℂ), HasBranch w a Q H U t ∧ Polarized w a Q (H t) ∧ (U t).det ≠ 0)
    {C : ℝ} {N : ℕ} (hb : ∀ᶠ t in 𝓝[≠] (0:ℂ),
      (∀ i, (weilForm w a Q (H t) i i).re ≤ C * ‖L t‖^N) ∧
      (∀ i j, ‖(U t * (formMatrix Q)⁻¹) i j‖ ≤ C * ‖L t‖^N)) :
    ∃ F : ℂ → Mat r, AnalyticAt ℂ F 0 ∧ (F 0).det ≠ 0 ∧
      ∀ᶠ t in 𝓝[≠] (0:ℂ), (F t).det ≠ 0 ∧ ∀ p, step a (F t) p = step a (U t * H t) p := by
  refine flag_extension_of_tests h fun p k e he s l b => ?_
  let D := ((Fintype.card (Rows r k):ℝ) * (1+‖b‖))^2 * |C|^(3*k)
  have hs := (hL.small (N*(3*k))).norm.const_mul D
  simp only [norm_zero,mul_zero,id_eq,norm_mul,norm_pow] at hs
  refine squeeze_zero' (h.mono fun t ht => mul_nonneg (ht.1.test he s l b).nonneg (norm_nonneg _)) ?_ hs
  filter_upwards [h,hb] with t ht hb
  have hc : C * ‖L t‖^N ≤ |C| * ‖L t‖^N := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hu := test_bound (U := U) he ht.2.1 (show 0 ≤ |C| * ‖L t‖^N by positivity)
    (fun i => (hb.1 i).trans hc) (fun i j => (hb.2 i j).trans hc) s l b
  refine (mul_le_mul_of_nonneg_right hu (norm_nonneg t)).trans_eq ?_
  unfold D
  rw [pow_mul ‖L t‖,mul_pow (|C|)]
  ring

end HodgeMinors
end ZilberPink.Coordinates
