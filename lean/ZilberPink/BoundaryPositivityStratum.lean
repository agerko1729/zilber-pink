import ZilberPink.BoundaryPositivityFamily
import ZilberPink.BoundaryPositivityIntrinsic
import ZilberPink.CollisionBranch

/-! A finite intersection-rank test in the coordinates of the presented
connection. No choice of Jordan basis enters this test. -/

namespace ZilberPink.Coordinates.BoundaryPositivity

open Matrix Filter WeightEstimate HodgeMinors
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {N : Mat r} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : E}

theorem weights_bounded (D : Chains N) {k : ℤ} (hk : k ∈ D.weights) : k ∈ Finset.Ioo (-(r:ℤ)) r := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hk
  have := length_lt D j.1
  have := j.2.isLt
  rw [Finset.mem_Ioo]
  unfold Chains.grade
  omega

def Stratum (a : Fin r → ℤ) (N B N' B' : Mat r) : Prop :=
  ∀ i k, k ∈ Finset.Ioo (-(r:ℤ)) r → intersectionDim a N B (a i) k = intersectionDim a N' B' (a i) k

theorem step_eq_center {F H : ℂ → Mat r} (hF : AnalyticAt ℂ F 0) (hH : AnalyticAt ℂ H 0)
    (h₀ : (F 0).det ≠ 0) (h₁ : (H 0).det ≠ 0)
    (he : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ p, step a (F z) p = step a (H z) p) :
    ∀ p, step a (F 0) p = step a (H 0) p := by
  apply (flagMatch_eq_zero a h₀ h₁).mp
  have ha := analyticAt_flagMatch a
    (fun i j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hF i) j)
    (fun i j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hH i) j)
  have hf := (continuous_id.matrix_det.continuousAt.comp hF.continuousAt).eventually_ne h₀
  have hh := (continuous_id.matrix_det.continuousAt.comp hH.continuousAt).eventually_ne h₁
  have hk : ∀ᶠ z in 𝓝[≠] (0:ℂ), flagMatch a (F z) (H z) = 0 := by
    filter_upwards [hf.filter_mono nhdsWithin_le_nhds,hh.filter_mono nhdsWithin_le_nhds,he] with z hf hh he
    exact (flagMatch_eq_zero a hf hh).mpr he
  exact tendsto_nhds_unique_of_frequently_eq
    (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds hk.frequently

theorem stratum_end (P : LogPencil w a Q) (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix P.N = P.N)
    {C B : ℂ × E → Mat r} {R : E → Mat r} {c : ℂ} (hc : c ≠ 0)
    (hC : AnalyticAt ℂ C (0,s)) (hB : AnalyticAt ℂ B (0,s)) (hd : (B (0,s)).det ≠ 0)
    (hR : ∀ᶠ y in 𝓝 s, (C (0,y)).det ≠ 0 ∧ C (0,y) * R y = (c • P.N) * C (0,y))
    (hf : ∀ p, step a (C (0,s)*B (0,s)) p = step a (P.A 0) p) :
    ∀ᶠ t in 𝓝 (0,s), Stratum a (R s) (B (0,s)) (R t.2) (B (0,t.2)) →
      Isotropic w a Q (C t * B t) → ∀ z, disk z = t.1 → phase P.N z * (C t * B t) ∈ polarizedFrames w a Q := by
  obtain ⟨D⟩ := exists_chains hr P.nilp
  have ht : (C (0,s)*B (0,s)).det ≠ 0 := by rw [det_mul];exact mul_ne_zero hR.self_of_nhds.1 hd
  have he := analytic_end P D hr (Relative.analytic_mul hC hB) ht hf
  have hh : ∀ᶠ y in 𝓝 s, ∀ p k, D.stepDim a (C (0,y)*B (0,y)) p k = intersectionDim a (R y) (B (0,y)) p k := by
    filter_upwards [hR] with y hy p k
    exact intersectionDim_eq D hc (hy.2.trans (smul_mul_assoc ..)) hy.1 _ _ _
  filter_upwards [he,(continuous_snd.tendsto ((0:ℂ),s)).eventually hh] with t he hy hS
  apply he
  intro i k hk
  simp only [hh.self_of_nhds,hy]
  exact (hS i k (weights_bounded D hk)).le

end
end ZilberPink.Coordinates.BoundaryPositivity
