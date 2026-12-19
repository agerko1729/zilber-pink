import ZilberPink.ACVGradedForm
import ZilberPink.ACVGrowth

/-! # Convergence of the rescaled polarization -/

namespace ZilberPink.Coordinates.WeightEstimate.Chains

open Matrix NormedSpace Filter
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H : ℂ → Mat r}
  {N : Mat r} (D : Chains N) (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N)

def form (Q : Matrix (Fin r) (Fin r) ℚ) (n : ℕ) := (D.change hr n).pushPairing Q

theorem form_basis (i j : D.Index) (n : ℕ) :
    pairing (D.form hr Q n) (D.B i) (D.B j) =
      (radius n:ℂ)^(-(D.grade i+D.grade j)) * pairing Q (D.B i) (D.B j) := by
  rw [form,RationalChange.pairing_pushPairing]
  simp only [change,dilation,D.graded_basis,pairing_eq_dotProduct,mulVec_smul,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,← mul_assoc,← zpow_add₀ (inv_ne_zero (radius_ne n))]
  rw [_root_.inv_zpow,_root_.zpow_neg,add_comm (D.grade j)]

theorem form_limit (h : Shift w a Q H (exp N)) (hn : IsNilpotent N) (u v : Vec r) :
    Tendsto (fun n => pairing (D.form hr Q n) u v) atTop (𝓝 (pairing (D.gradedForm hr Q) u v)) := by
  have hb (i j : D.Index) : Tendsto (fun n => pairing (D.form hr Q n) (D.B i) (D.B j))
      atTop (𝓝 (pairing (D.gradedForm hr Q) (D.B i) (D.B j))) := by
    simp only [D.form_basis,D.gradedForm_basis]
    rcases lt_trichotomy (D.grade i + D.grade j) 0 with he|he|he
    · simp [D.pairing_negative h hn i j he]
    · simp [he]
    rw [if_neg he.ne']
    simpa only [zero_mul] using (negative_power (neg_neg_of_pos he)).mul_const (pairing Q (D.B i) (D.B j))
  have he (P : Matrix (Fin r) (Fin r) ℚ) : pairing P u v =
      ∑ j, D.B.repr v j * ∑ i, D.B.repr u i * pairing P (D.B i) (D.B j) := by
    conv_lhs => rw [← D.B.sum_repr u,← D.B.sum_repr v]
    simp only [pairing_eq_dotProduct,mulVec_sum,mulVec_smul,dotProduct_sum,dotProduct_smul,
      sum_dotProduct,smul_dotProduct,smul_eq_mul]
  simp_rw [he]
  exact tendsto_finsetSum _ fun j _ => (tendsto_finsetSum _ fun i _ => (hb i j).const_mul _).const_mul _

theorem form_matrix_limit (h : Shift w a Q H (exp N)) (hn : IsNilpotent N) :
    Tendsto (fun n => (D.form hr Q n).map (algebraMap ℚ ℂ)) atTop
      (𝓝 ((D.gradedForm hr Q).map (algebraMap ℚ ℂ))) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simpa only [pairing_eq_dotProduct,mulVec_single_one,single_one_dotProduct,col_apply] using
    D.form_limit hr h hn (Pi.single i 1) (Pi.single j 1)

theorem skew_N (h : Shift w a Q H (exp N)) (hn : IsNilpotent N) (u v : Vec r) :
    pairing (D.gradedForm hr Q) (N.mulVec u) v = -pairing (D.gradedForm hr Q) u (N.mulVec v) := by
  refine tendsto_nhds_unique (D.form_limit hr h hn _ _) (((D.form_limit hr h hn _ _).neg).congr'
    (Eventually.of_forall fun n => ?_))
  let e := D.change hr n
  have he : e.v * N = (radius n:ℂ)^2 • N * e.v := by
    have hp := D.dilation_comm (radius n) (radius_ne n)
    change e.l * _ = N * e.l at hp
    calc
      _ = e.v * (N * e.l) * e.v := by simp only [mul_assoc,e.lv,mul_one]
      _ = _ := by rw [← hp,← mul_assoc,e.vl,one_mul]
  have hs (u) : e.v.mulVec (N.mulVec u) = (radius n:ℂ)^2 • N.mulVec (e.v.mulVec u) := by
    rw [mulVec_mulVec,he,← mulVec_mulVec,smul_mulVec]
  change -pairing (e.pushPairing Q) u (N.mulVec v) = pairing (e.pushPairing Q) (N.mulVec u) v
  rw [e.pairing_pushPairing,e.pairing_pushPairing,hs,hs]
  simp only [pairing_eq_dotProduct,mulVec_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul]
  rw [← pairing_eq_dotProduct,← pairing_eq_dotProduct,(h.adjoint_flow hn _ _).2,mul_neg]

end
end ZilberPink.Coordinates.WeightEstimate.Chains
