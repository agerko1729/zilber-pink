import ZilberPink.SpinRotateCayley

/-! Real infinitesimal isometries can be approximated by rational ones. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Rotation

local notation "ι" => algebraMap ℚ ℂ
variable {Q : Square 3 ℚ} {X : Mat 3}

private theorem rational_limit (hr : X.map (starRingEnd ℂ) = X) :
    ∃ A : ℕ → Square 3 ℚ, Tendsto (fun n => (A n).map ι) atTop (𝓝 X) := by
  have h (i j : Fin 3) : ∃ a : ℕ → ℚ, Tendsto (fun n => (a n : ℂ)) atTop (𝓝 (X i j)) := by
    obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast (X i j).re)
    choose v hv using hu
    have he : ((X i j).re : ℂ) = X i j := Complex.conj_eq_iff_re.mp (congrFun (congrFun hr i) j)
    refine ⟨v,?_⟩
    have hh := (Complex.continuous_ofReal.tendsto _).comp ht
    simpa only [comp_def, ← hv, Complex.ofReal_ratCast, he] using hh
  choose a ha using h
  exact ⟨fun n i j => a i j n, tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ha i j⟩

theorem skew_limit (hd : Q.det ≠ 0) (hs : Q.transpose = Q)
    (hr : X.map (starRingEnd ℂ) = X) (hk : X.transpose * Q.map ι = -(Q.map ι * X)) :
    ∃ A : ℕ → Square 3 ℚ, (∀ n, (A n).transpose * Q = -(Q * A n)) ∧
      Tendsto (fun n => (A n).map ι) atTop (𝓝 X) := by
  let M := Q.map ι
  have hu := isUnit_iff_ne_zero.mpr hd
  have hm : IsUnit M.det := by
    rw [isUnit_iff_ne_zero,show M.det = ι Q.det from ((ι).map_det Q).symm,map_ne_zero]
    exact hd
  have hsm : M.transpose = M := congrArg (fun A : Square 3 ℚ => A.map ι) hs
  let Y := (2 : ℂ)⁻¹ • (M * X)
  have hy : Y.map (starRingEnd ℂ) = Y := by
    have hh : (M*X).map (starRingEnd ℂ) = M*X := by
      rw [Matrix.map_mul,hr]
      congr 1
      ext; simp [M]
    ext i j
    simp only [Y, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,map_mul,map_inv₀,map_ofNat]
    rw [show (starRingEnd ℂ) ((M*X) i j) = _ from congrFun (congrFun hh i) j]
  obtain ⟨B,hB⟩ := rational_limit hy
  let A := fun n => Q⁻¹ * (B n - (B n).transpose)
  refine ⟨A,?_,?_⟩
  · intro n
    simp only [A,transpose_mul,transpose_sub,transpose_transpose,transpose_nonsing_inv,hs,
      mul_assoc,Q.nonsing_inv_mul hu,mul_one,Q.mul_nonsing_inv_cancel_left _ hu,neg_sub]
  have he : M⁻¹ * (Y - Y.transpose) = X := by
    change X.transpose * M = -(M * X) at hk
    rw [show Y.transpose = -Y by simp [Y,transpose_mul,hsm,hk],sub_neg_eq_add,
      ← two_smul ℂ,show Y = (2 : ℂ)⁻¹ • (M * X) from rfl,smul_smul,
      mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul,M.nonsing_inv_mul_cancel_left _ hm]
  have hc : Continuous (fun Z : Mat 3 => M⁻¹ * (Z - Z.transpose)) :=
    continuous_const.mul (continuous_id.sub continuous_id.matrix_transpose)
  rw [← he]
  refine ((hc.tendsto Y).comp hB).congr' (Eventually.of_forall fun n => ?_)
  change M⁻¹ * ((B n).map ι - ((B n).map ι).transpose) = (A n).map ι
  rw [show A n = Q⁻¹ * (B n - (B n).transpose) from rfl,Matrix.map_mul,EndHodge.map_inv ι hd]
  congr 1
  ext; simp

theorem near_cayley (hd : Q.det ≠ 0) (hs : Q.transpose = Q)
    (hr : X.map (starRingEnd ℂ) = X) (hk : X.transpose * Q.map ι = -(Q.map ι * X))
    (hp : (1+X).det ≠ 0) (hn : (1-X).det ≠ 0)
    {U : Set (Mat 3)} (hU : U ∈ 𝓝 (cayley X)) :
    ∃ R : RationalChange 3, Isom Q R ∧ R.l ∈ U := by
  obtain ⟨A,hA,h⟩ := skew_limit hd hs hr hk
  have h₁ : Continuous (fun X : Mat 3 => (1+X).det) := (continuous_const.add continuous_id).matrix_det
  have h₂ : Continuous (fun X : Mat 3 => (1-X).det) := (continuous_const.sub continuous_id).matrix_det
  obtain ⟨n,⟨hp',hn'⟩,hu⟩ := (h.eventually (((h₁.continuousAt.eventually_ne hp).and
    (h₂.continuousAt.eventually_ne hn)).and ((continuousAt_cayley hn).tendsto.eventually hU))).exists
  obtain ⟨R,hR,he⟩ := rational_cayley (hA n) hp' hn'
  exact ⟨R,hR,he.symm ▸ hu⟩

end Rotation

end
end ZilberPink.Fuchsian.SpinSquare
