import ZilberPink.GramVolumeJacobi
import ZilberPink.GramLeakSpectrum

namespace ZilberPink.GramVolume

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix Unitary GramLeak Energy.Hermitian
open scoped ComplexOrder
variable {r : ℕ}

private theorem choose_shift {a δ : ℝ} (ha : 0 ≤ a) (hd : 0 < δ) :
    ∃ b : ℝ, 0 ≤ b ∧ 0 < a+b ∧ Real.log (max 1 a) ≤ Real.log (a+b)-Real.log (1+b)+δ := by
  by_cases h : 1 ≤ a
  · refine ⟨0,le_rfl,by linarith,?_⟩
    rw [max_eq_right h,add_zero,add_zero,Real.log_one]
    linarith
  let b := (Real.exp δ - 1)⁻¹
  have ht : 0 < Real.exp δ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hd)
  have hb : 0 < b := inv_pos.mpr ht
  have he : 1+b = Real.exp δ*b := by
    have he := mul_inv_cancel₀ ht.ne'
    change (Real.exp δ - 1)*b = 1 at he
    linarith
  refine ⟨b,hb.le,by linarith,?_⟩
  rw [max_eq_left (le_of_not_ge h),Real.log_one,he,Real.log_mul (Real.exp_ne_zero _) hb.ne',Real.log_exp]
  linarith [Real.log_le_log hb (show b ≤ a+b by linarith)]

private theorem logdet_unitary (U : unitary (Mat r)) (A : Mat r) :
    logdet (conjStarAlgAut ℂ _ U A) = logdet A := by
  rw [logdet,conjStarAlgAut_apply,det_mul_comm,← mul_assoc,coe_star_mul_self,one_mul]
  rfl

private theorem logdet_diag (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) :
    logdet (diagonal (fun i => (a i:ℂ))) = (∑ i, Real.log (a i))/2 := by
  rw [logdet,det_diagonal,norm_prod]
  have he (i : Fin r) : ‖(a i:ℂ)‖ = a i := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (ha i)]
  simp only [he,Real.log_prod (fun i _ => (ha i).ne')]

private theorem conjugate_diag (U : unitary (Mat r)) (a b : Fin r → ℝ) :
    conjStarAlgAut ℂ _ U (diagonal (fun i => (a i:ℂ))) + conjStarAlgAut ℂ _ U (diagonal (fun i => (b i:ℂ))) =
    conjStarAlgAut ℂ _ U (diagonal (fun i => ((a i+b i:ℝ):ℂ))) := by
  rw [← map_add,diagonal_add]
  simp only [Complex.ofReal_add]

/-- Testing against auxiliary positive matrices recovers all
expanding directions with arbitrarily small error. -/
theorem positive_of_tests (T : Mat r) {L : ℝ}
    (h : ∀ B : Mat r, B.PosSemidef → logdet (Tᴴ*T+B) - logdet (1+B) ≤ L) : positive T ≤ L := by
  let H := isHermitian_conjTranspose_mul_self T
  have he : H.eigenvalues = square T :=
    (H.eigenvalues_eq_eigenvalues_iff _).mpr (charpoly_mul_comm Tᴴ T)
  let U := H.eigenvectorUnitary
  let F := fun a : Fin r → ℝ => conjStarAlgAut ℂ _ U (diagonal (fun i => (a i:ℂ)))
  have hf : Tᴴ*T = F (square T) := by
    rw [← he]
    exact H.spectral_theorem
  have ho : F (fun _ => 1) = 1 := by simp [F]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := ε/((r:ℝ)+1)
  have hd : 0 < δ := by unfold δ;positivity
  choose b hb hp hu using fun i => choose_shift (square_nonneg T i) hd
  have hs : (F b).PosSemidef := by
    have h₁ : (diagonal (fun i => (b i:ℂ))).PosSemidef :=
      PosSemidef.diagonal fun i => Complex.nonneg_iff.mpr ⟨hb i,rfl⟩
    exact h₁.mul_mul_conjTranspose_same U.val
  have hh := h _ hs
  have hr (a : Fin r → ℝ) (h : ∀ i, 0 < a i+b i) :
      logdet (F a+F b) = (∑ i, Real.log (a i+b i))/2 := by
    unfold F
    rw [conjugate_diag,logdet_unitary,logdet_diag _ h]
  rw [hf,← ho,hr _ hp,hr _ (fun i => add_pos_of_pos_of_nonneg zero_lt_one (hb i))] at hh
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hu i
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hδ : δ*((r:ℝ)+1) = ε := div_mul_cancel₀ _ (by positivity)
  unfold positive
  linarith only [hδ,hε,hd,hh,hsum]

end
end ZilberPink.GramVolume
