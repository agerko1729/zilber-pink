import ZilberPink.GramLeakScalar
import ZilberPink.GramLeakScalarNorm
import ZilberPink.CauchyGateLocalGrowth

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open FrameTaylor CauchyJet CauchyGate Matrix
open scoped Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I] {r R B : ℝ} {F : ℂ → Matrix I I ℂ}

theorem series_norm (h : MatrixDisk F r B) (hr : 0 < r) (hR : 1 ≤ R) (hi : r⁻¹ ≤ R) (hu : r ≤ R) (d : ℕ) :
    ‖series (jets F) d‖ ≤ B*(2*R)^(2*d) := by
  have h0 : ‖(0:ℂ)‖ ≤ r := by simpa using hr.le
  have hb : 0 ≤ B := (norm_nonneg _).trans (h.bound _ h0)
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖eu ((series (jets F) d).mulVec v.ofLp)‖ ≤ _
  have he := series_read F (polynomial v.ofLp) (h.analytic 0 h0) (polynomial_at _ _) d
  rw [read_polynomial] at he
  change (series (jets F) d).mulVec v.ofLp = _ at he
  rw [he,two_mul d]
  simpa only [zero_add] using h.read_bound hr hR hi (s := 0) (by simpa using hu) v.ofLp d

theorem shift_norm (hr : 0 < r) (hR : 1 ≤ R) (hi : r⁻¹ ≤ R) {p q : ℂ}
    (hu : ‖q-p‖+r ≤ R) (d l : ℕ) : ‖shift I p q d l‖ ≤ (2*R)^(l+d) := by
  have h : MatrixDisk (fun _ => (1 : Matrix I I ℂ)) r 1 := by
    refine ⟨fun _ _ _ _ => analyticAt_const,fun _ _ => ?_⟩
    simpa using (Matrix.permMatrix_l2_opNorm_le (𝕜 := ℂ) (1 : Equiv.Perm I))
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖eu ((shift I p q d l).mulVec v.ofLp)‖ ≤ _
  rw [shift_read]
  simpa only [one_mulVec,one_mul] using h.read_bound hr hR hi hu v.ofLp l

theorem inverse_mult_norm (hr : 0 < r) (hR : 1 ≤ R) (hi : r⁻¹ ≤ R) (hu : r ≤ R)
    {s : ℂ} (hs : 2*r ≤ ‖s‖) (d l : ℕ) :
    ‖mult I (fun t => (s+t)⁻¹^d) l‖ ≤ (2*R)^(d+2*l) := by
  let A : ℂ → Matrix I I ℂ := fun t => (s+t)⁻¹^d • 1
  have ha (t : ℂ) (ht : ‖t‖ ≤ r) : r ≤ ‖s+t‖ := by
    have h := norm_sub_le (s+t) t
    rw [add_sub_cancel_right] at h
    linarith
  have hb : MatrixDisk A r ((2*R)^d) := by
    constructor
    · intro t ht i j
      have hn : s+t ≠ 0 := norm_pos_iff.mp (hr.trans_le (ha _ ht))
      exact (((analyticAt_const.add analyticAt_id).inv hn).pow d).mul analyticAt_const
    · intro t ht
      have h₁ : ‖(1 : Matrix I I ℂ)‖ ≤ 1 := by
        simpa using (Matrix.permMatrix_l2_opNorm_le (𝕜 := ℂ) (1 : Equiv.Perm I))
      unfold A
      rw [norm_smul,norm_pow,norm_inv]
      exact (mul_le_of_le_one_right (by positivity) h₁).trans
        (pow_le_pow_left₀ (by positivity) ((inv_anti₀ hr (ha _ ht)).trans (by linarith)) d)
  rw [mult_series,pow_add]
  exact series_norm hb hr hR hi hu l

theorem scale_norm {d : ℕ} {s : ℂ} (hR : 1 ≤ R) (hs : ‖s‖ ≤ R)
    (f : Fin d → ℕ) (hf : ∀ i, f i ≤ d) :
    ‖scale I (fun i => s^(f i))‖ ≤ (2*R)^(2*d) := by
  rw [mul_pow,two_mul d]
  refine scalar_bound (by positivity) fun i j => ?_
  by_cases he : i = j
  · subst j
    rw [diagonal_apply_eq,norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hs _).trans (pow_le_pow_right₀ hR ((hf i).trans (by omega)))
  · rw [diagonal_apply_ne _ he,norm_zero]
    positivity

end
end ZilberPink.GramLeak
