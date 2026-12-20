import ZilberPink.BoundaryPositivityOpen
import ZilberPink.BoundaryPositivityScale
import ZilberPink.ACVGradedForm

/-! The rational Jordan grading need not preserve the original pairing.
Its pullback by inverse dilation tends to the weight-zero part. -/

namespace ZilberPink.Coordinates.BoundaryPositivity

open Matrix Filter WeightEstimate NormedSpace
open scoped Topology
noncomputable section

variable {r : ℕ} {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {N : Mat r} {H : ℂ → Mat r} (D : Chains N) (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N)

theorem pull_apply (M : Mat r) (u v : Vec r) :
    dotProduct u ((pull Q M).mulVec v) = pairing Q (M.mulVec u) (M.mulVec v) := by
  rw [pull,←mulVec_mulVec,←mulVec_mulVec,dotProduct_transpose_mulVec,dotProduct_comm,pairing_eq_dotProduct]

theorem pull_entry (M : Mat r) (i j : Fin r) :
    pull Q M i j = pairing Q (M.mulVec (Pi.single i 1)) (M.mulVec (Pi.single j 1)) := by
  rw [←pull_apply,mulVec_single_one,single_one_dotProduct,col_apply]

theorem pull_basis (s : ℂ) (hs : s ≠ 0) (i j : D.Index) :
    dotProduct (D.B i) ((pull Q (D.dilation s⁻¹)).mulVec (D.B j)) =
      s^(-(D.grade i+D.grade j)) * pairing Q (D.B i) (D.B j) := by
  rw [pull_apply]
  simp only [Chains.dilation,D.graded_basis,pairing_eq_dotProduct,mulVec_smul,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,←mul_assoc,←zpow_add₀ (inv_ne_zero hs)]
  rw [_root_.inv_zpow,_root_.zpow_neg,add_comm (D.grade j)]

theorem pull_limit (h : Shift w a Q H (exp N)) (hn : IsNilpotent N) :
    Tendsto (fun s : ℝ => pull Q (D.dilation (s:ℂ)⁻¹)) atTop
      (𝓝 ((D.gradedForm hr Q).map (algebraMap ℚ ℂ))) := by
  let f := fun (M : Mat r) (u v : Vec r) => dotProduct u (M.mulVec v)
  let A := fun s : ℝ => pull Q (D.dilation (s:ℂ)⁻¹)
  let J := (D.gradedForm hr Q).map (algebraMap ℚ ℂ)
  have hb (i j : D.Index) : Tendsto (fun s => f (A s) (D.B i) (D.B j)) atTop
      (𝓝 (f J (D.B i) (D.B j))) := by
    have hh : Tendsto (fun s : ℝ => (s:ℂ)^(-(D.grade i+D.grade j)) * pairing Q (D.B i) (D.B j))
        atTop (𝓝 (pairing (D.gradedForm hr Q) (D.B i) (D.B j))) := by
      rw [D.gradedForm_basis]
      rcases lt_trichotomy (D.grade i+D.grade j) 0 with he|he|he
      · simp [D.pairing_negative h hn i j he]
      · simp [he]
      rw [if_neg he.ne']
      simpa only [zero_mul,id_eq] using
        (negative_power tendsto_id (neg_neg_of_pos he)).mul_const (pairing Q (D.B i) (D.B j))
    rw [pairing_eq_dotProduct (D.gradedForm hr Q)] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    exact (pull_basis D _ (Complex.ofReal_ne_zero.mpr hs.ne') i j).symm
  have he (M : Mat r) (u v : Vec r) : f M u v =
      ∑ j, D.B.repr v j * ∑ i, D.B.repr u i * f M (D.B i) (D.B j) := by
    conv_lhs => rw [←D.B.sum_repr u,←D.B.sum_repr v]
    simp only [f,mulVec_sum,mulVec_smul,dotProduct_sum,dotProduct_smul,
      sum_dotProduct,smul_dotProduct,smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  have hu (u v : Vec r) : Tendsto (fun s => f (A s) u v) atTop (𝓝 (f J u v)) := by
    simp_rw [he _ u v]
    exact tendsto_finsetSum _ fun j _ => (tendsto_finsetSum _ fun i _ => (hb i j).const_mul _).const_mul _
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simpa only [f,mulVec_single_one,single_one_dotProduct,col_apply] using hu (Pi.single i 1) (Pi.single j 1)

end
end ZilberPink.Coordinates.BoundaryPositivity
