import ZilberPink.ACHWeight
import ZilberPink.ABNGram

/-!
# A polynomial bound on the scalar hyperplane tests

Only the diagonal of the Weil form and the entries of
the untwisting matrix composed with the inverse polarization
are needed.
-/

namespace ZilberPink.Coordinates.HodgeMinors

open Matrix Plucker
open scoped ComplexOrder

noncomputable section

variable {r k : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}

def formMatrix (Q : Matrix (Fin r) (Fin r) ℚ) := (Q.map (algebraMap ℚ ℂ)).transpose

theorem formMatrix_det (hB : Polarized w a Q B) : (formMatrix Q).det ≠ 0 := by
  have he : (Q.det:ℂ) = (Q.map (algebraMap ℚ ℂ)).det := (algebraMap ℚ ℂ).map_det Q
  rw [formMatrix,det_transpose,← he]
  exact_mod_cast hB.nondegenerate

private theorem untwist_identity (hB : Polarized w a Q B) (U : Mat r) (e : Rows r k) :
    (power k (U * (formMatrix Q)⁻¹)).mulVec ((power k (weilForm w a Q B)).mulVec (wedge e B)) =
      twist w k (level a e) • wedge e (U * B) := by
  let D := diagonal (fun s : Rows r k => twist w k (level a s))
  have hd : D.mulVec (wedge e 1) = twist w k (level a e) • wedge e 1 := by
    ext s
    rw [show D = diagonal _ from rfl,mulVec_diagonal]
    by_cases h : level a s = level a e
    · simp [h]
    simp [wedge_level a e s h]
  rw [mulVec_mulVec,← power_mul,show weilForm w a Q B = formMatrix Q * torusOperator w a B Complex.I from rfl,
    mul_assoc,← mul_assoc (formMatrix Q)⁻¹,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (formMatrix_det hB)),
    one_mul,wedge_eq e B,power_mul,← mulVec_mulVec,mulVec_mulVec _ (power k (torusOperator w a B Complex.I)),
    power_weil hB,← mulVec_mulVec,hd,mulVec_smul,mulVec_smul,← wedge_eq,← wedge_mul]

private theorem norm_power {A : Mat r} {s t : Rows r k} {C : ℝ}
    (h : ∀ i, ‖A (s i) (t i)‖ ≤ C) : ‖power k A s t‖ ≤ C^k := by
  rw [power,norm_prod]
  simpa using Finset.prod_le_prod (s := Finset.univ) (fun i _ => norm_nonneg _) (fun i _ => h i)

theorem test_bound {H U : ℂ → Mat r} {x : ℂ} {e : Rows r k} (he : Select a p e)
    (hB : Polarized w a Q (H x)) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ i, (weilForm w a Q (H x) i i).re ≤ C)
    (hu : ∀ i j, ‖(U x * (formMatrix Q)⁻¹) i j‖ ≤ C) (s l : Rows r k) (b : ℂ) :
    test w a Q H U e s l b x ≤ ((Fintype.card (Rows r k):ℝ) * (1+‖b‖))^2 * C^(3*k) := by
  let v := wedge e (H x)
  let y := wedge e (U x * H x)
  let W := weilForm w a Q (H x)
  let z := (power k W).mulVec v
  let T := U x * (formMatrix Q)⁻¹
  have hW : W.PosDef := weil_posDef hB
  have hp := he.wedge_pos hB
  have hval : MetricCompact.quadratic (power k W) v = value w Q (level a e) v := by
    rw [show v = _ from wedge_eq e (H x)]
    exact (value_eq hB (wedge_level a e)).symm
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖z i‖) ⟨s,Finset.mem_univ _⟩
  have hdiag : (power k W i i).re ≤ C^k := by
    refine (Complex.re_le_norm _).trans (norm_power fun j => ?_)
    rw [Tensor.norm_diag_of_posSemidef hW.posSemidef]
    exact hd _
  have hb : ‖z i‖^2 ≤ C^k * value w Q (level a e) v := by
    rw [← hval]
    exact (Tensor.coordinate_gram (power_pos k hW).posSemidef v i).trans
      (mul_le_mul_of_nonneg_right hdiag (hp.le.trans_eq hval.symm))
  let A := (Fintype.card (Rows r k):ℝ) * C^k * ‖z i‖
  have ha (j : Rows r k) : ‖y j‖ ≤ A := by
    have hh := congrArg (fun u : Rows r k → ℂ => ‖u j‖) (untwist_identity hB (U x) e)
    change ‖(power k T).mulVec z j‖ = ‖twist w k (level a e) * y j‖ at hh
    rw [norm_mul,twist,norm_zpow,Complex.norm_I,_root_.one_zpow,one_mul] at hh
    rw [← hh]
    calc
      _ ≤ ∑ t, ‖power k T j t * z t‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Rows r k, C^k * ‖z i‖ := by
        refine Finset.sum_le_sum fun t ht => ?_
        rw [norm_mul]
        exact mul_le_mul (norm_power fun _ => hu _ _) (hi t ht) (norm_nonneg _) (by positivity)
      _ = A := by simp [A,mul_assoc]
  let D := (Fintype.card (Rows r k):ℝ) * (1 + ‖b‖)
  have hh : ‖y s - b * y l‖ ≤ D * C^k * ‖z i‖ := calc
    _ ≤ ‖y s‖ + ‖b * y l‖ := norm_sub_le _ _
    _ ≤ A + ‖b‖ * A := by rw [norm_mul]; exact add_le_add (ha s) (mul_le_mul_of_nonneg_left (ha l) (norm_nonneg _))
    _ = _ := by unfold A D; ring
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ (D * C^k * ‖z i‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hh _
    _ ≤ (D * C^k)^2 * (C^k * value w Q (level a e) v) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = _ := by rw [mul_comm 3 k,pow_mul]; unfold D v; ring

end
end ZilberPink.Coordinates.HodgeMinors
