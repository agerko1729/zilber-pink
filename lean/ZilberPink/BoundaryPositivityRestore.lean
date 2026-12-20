import ZilberPink.BoundaryPositivityForm
import ZilberPink.BoundaryPositivityFlag
import ZilberPink.ACWTwist

/-! Undoing the dilation and real translation of the logarithmic variable. -/

namespace ZilberPink.Coordinates.BoundaryPositivity

open Matrix Filter WeightEstimate HodgeMinors NormedSpace
open scoped Topology
noncomputable section

variable {r : ℕ} {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {N : Mat r}
  {H : ℂ → Mat r} (D : Chains N) (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N)

theorem phase_isometry (h : Shift w a Q H (exp N)) (hn : IsNilpotent N) (z : ℂ) (u v : Vec r) :
    pairing Q ((phase N z).mulVec u) ((phase N z).mulVec v) = pairing Q u v := by
  rw [show phase N z = exp (z • N) from rfl,(h.adjoint_flow hn _ _).1 z,smul_neg,←neg_smul]
  change pairing Q u ((phase N (-z)).mulVec ((phase N z).mulVec v)) = _
  rw [mulVec_mulVec,phase_neg_mul,one_mulVec]

theorem isotropic_phase (h : Shift w a Q H (exp N)) (hn : IsNilpotent N) (z : ℂ) {B : Mat r}
    (hi : Isotropic w a Q B) : Isotropic w a Q (phase N z * B) := by
  intro p u v hu hv
  rw [step,columnSpace_mul] at hu hv
  obtain ⟨_,hu,rfl⟩ := hu
  obtain ⟨_,hv,rfl⟩ := hv
  rw [phase_isometry h hn]
  exact hi p _ _ hu hv

open scoped Matrix.Norms.Frobenius in
theorem dilation_flow (s : ℂ) (hs : s ≠ 0) :
    D.dilation s * phase N (s^2 * Complex.I) = phase N Complex.I * D.dilation s := by
  have he : SemiconjBy (D.dilation s) ((s^2 * Complex.I) • N) (Complex.I • N) := by
    unfold SemiconjBy
    rw [mul_comm,←smul_smul,mul_smul_comm,D.dilation_comm s hs,smul_mul_assoc]
  exact he.exp_right

def restore (D : Chains N) (z : ℂ) := phase N z.re * D.dilation (Real.sqrt z.im : ℂ)⁻¹

theorem restore_eq {z : ℂ} (hz : 0 < z.im) (F : Mat r) :
    restore D z * normalized D (Real.sqrt z.im) F = phase N z * F := by
  let s : ℂ := Real.sqrt z.im
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hz).ne'
  have he : (z.re:ℂ) + s^2 * Complex.I = z := by
    rw [show s = _ from rfl,←Complex.ofReal_pow,Real.sq_sqrt hz.le,Complex.re_add_im]
  have hl : D.dilation s⁻¹ * D.dilation s = 1 := by simpa using D.dilation_inv _ (inv_ne_zero hs)
  change phase N z.re * D.dilation s⁻¹ * (phase N Complex.I * D.dilation s * F) = _
  rw [←dilation_flow D s hs]
  rw [←mul_assoc,←mul_assoc,mul_assoc (phase N z.re) (D.dilation _),hl,mul_one,←phase_add,he]

theorem restore_det {z : ℂ} (hz : 0 < z.im) : (restore D z).det ≠ 0 := by
  have he := congrArg Matrix.det (restore_eq D hz 1)
  rw [mul_one,det_mul] at he
  intro h
  rw [h,zero_mul] at he
  exact phase_det N z he.symm

include hr in
theorem restore_real (z : ℂ) : (restore D z).map (starRingEnd ℂ) = restore D z := by
  have hi : (D.dilation (Real.sqrt z.im : ℂ)⁻¹).map (starRingEnd ℂ) = D.dilation (Real.sqrt z.im : ℂ)⁻¹ :=
    D.graded_fixed (hr (starRingAut (R := ℂ))) (fun k => by simp)
  have he : (phase N z.re).map (starRingEnd ℂ) = phase N z.re := by
    apply D.matrix_ext
    intro i
    rw [←star_star (D.B i),star_apply,SplitLimit.star_phase (hr (starRingAut (R := ℂ)))]
    simp
  rw [restore,Matrix.map_mul,he,hi]

theorem restore_form (h : Shift w a Q H (exp N)) (hn : IsNilpotent N) (z : ℂ) :
    pull Q (restore D z) = pull Q (D.dilation (Real.sqrt z.im : ℂ)⁻¹) := by
  ext i j
  rw [pull_entry,pull_entry,restore,←mulVec_mulVec,←mulVec_mulVec,phase_isometry h hn]

theorem restore_limit (h : Shift w a Q H (exp N)) (hn : IsNilpotent N)
    {α : Type*} {l : Filter α} {z : α → ℂ} (hy : Tendsto (fun x => (z x).im) l atTop) :
    Tendsto (fun x => pull Q (restore D (z x))) l (𝓝 ((D.gradedForm hr Q).map (algebraMap ℚ ℂ))) := by
  simp_rw [restore_form D h hn]
  exact (pull_limit D hr h hn).comp (Real.tendsto_sqrt_atTop.comp hy)

end
end ZilberPink.Coordinates.BoundaryPositivity
