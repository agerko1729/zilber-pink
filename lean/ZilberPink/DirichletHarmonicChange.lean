import ZilberPink.DirichletHarmonicField
import ZilberPink.DirichletExhaustMetric

/-!
# Invariance of the comparison under constant frame changes
-/

namespace ZilberPink.Energy.Dirichlet.Comparison

open Matrix Filter Hermitian Set
open scoped Topology Matrix.Norms.Frobenius ComplexOrder ContDiff
noncomputable section

variable {r : ℕ} {H K H' K' : ℂ → Mat r} {z : ℂ} {T : Mat r}

private def cj (T A : Mat r) := T⁻¹ * A * T

private theorem cj_mul (h : IsUnit T.det) (A B : Mat r) : cj T A * cj T B = cj T (A * B) := by
  simp only [cj,mul_assoc,← mul_assoc T T⁻¹,mul_nonsing_inv _ h,one_mul]

private theorem cj_sub (T A B : Mat r) : cj T A - cj T B = cj T (A - B) := by
  simp only [cj,mul_sub,sub_mul]

private theorem cj_trace (h : IsUnit T.det) (A : Mat r) : (cj T A).trace = A.trace := by
  rw [cj,trace_mul_comm,← mul_assoc,mul_nonsing_inv _ h,one_mul]

private theorem pull_ratio (h : IsUnit T.det) (A B : Mat r) :
    (pull T A)⁻¹ * pull T B = cj T (A⁻¹ * B) := by
  have ht : IsUnit Tᴴ.det := by simpa [det_conjTranspose] using h
  simp only [pull_apply,cj,Matrix.mul_inv_rev,mul_assoc,← mul_assoc Tᴴ⁻¹ Tᴴ,nonsing_inv_mul _ ht,one_mul]

private theorem vel_pull (ht : IsUnit T.det) (hd : DifferentiableAt ℝ H z)
    (he : H' =ᶠ[𝓝 z] pull T ∘ H) (v : ℂ) : vel H' v z = cj T (vel H v z) := by
  have hv : D v H' z = pull T (D v H z) := DFunLike.congr_fun
    (he.fderiv_eq.trans ((pull T).hasFDerivAt.comp z hd.hasFDerivAt).fderiv) v
  simp only [vel,Pi.mul_apply,Pi.inv_apply,hv,he.eq_of_nhds,Function.comp_apply,pull_ratio ht]

theorem invariant (ht : IsUnit T.det) (hh : DifferentiableAt ℝ H z) (hk : DifferentiableAt ℝ K z)
    (he : H' =ᶠ[𝓝 z] pull T ∘ H) (hf : K' =ᶠ[𝓝 z] pull T ∘ K) (s : ℝ) (v : ℂ) :
    flux s H' K' v z = flux s H K v z ∧ rate s H' K' v z = rate s H K v z := by
  have hb : blend s (K' z) (H' z) = pull T (blend s (K z) (H z)) := by
    rw [he.eq_of_nhds,hf.eq_of_nhds]
    exact blend_change T s (K z) (H z)
  have hl : left s (H' z) (K' z) = cj T (left s (H z) (K z)) := by
    rw [left,hb,he.eq_of_nhds,Function.comp_apply,pull_ratio ht]
    rfl
  have hr : right s (H' z) (K' z) = cj T (right s (H z) (K z)) := by
    rw [right,hb,hf.eq_of_nhds,Function.comp_apply,pull_ratio ht]
    rfl
  simp only [flux,testField,test,rate,timeRate,vel_pull ht hh he,vel_pull ht hk hf,hl,hr,cj_mul ht,
    cj_sub,cj_trace ht,and_self]

theorem continuous_vel (hh : ContDiffAt ℝ 1 H z) (h : (H z).PosDef) (v : ℂ) : ContinuousAt (vel H v) z :=
  (smoothInv hh h).continuousAt.mul ((hh.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)

theorem continuous_pair_rate {s : ℝ} (hh : ContDiffAt ℝ 1 H z) (hk : ContDiffAt ℝ 1 K z)
    (h : (H z).PosDef) (k : (K z).PosDef) (hs : s ∈ Icc 0 1) (v : ℂ) :
    ContinuousAt (fun p : ℝ × ℂ => rate p.1 H K v p.2) (s,z) := by
  have hc : ContinuousAt Prod.snd (s,z) := continuousAt_snd
  exact continuous_rate continuousAt_fst (hh.continuousAt.comp hc) (hk.continuousAt.comp hc)
    ((continuous_vel hh h v).comp hc) ((continuous_vel hk k v).comp hc) hs h k

theorem integral_pair_rate (hh : ContDiffAt ℝ 1 H z) (hk : ContDiffAt ℝ 1 K z)
    (h : ∀ᶠ y in 𝓝 z, (H y).PosDef) (k : ∀ᶠ y in 𝓝 z, (K y).PosDef) :
    (∫ s in Ioc (0:ℝ) 1, rate s H K 1 z + rate s H K Complex.I z) =
      Hermitian.density K z - Hermitian.density H z := by
  have hi (v : ℂ) : MeasureTheory.IntegrableOn (fun s => rate s H K v z) (Ioc 0 1) :=
    (ContinuousOn.integrableOn_compact isCompact_Icc fun s hs =>
      (continuous_rate continuousAt_id continuousAt_const continuousAt_const continuousAt_const
        continuousAt_const hs h.self_of_nhds k.self_of_nhds).continuousWithinAt).mono_set Ioc_subset_Icc_self
  have he (M : ℂ → Mat r) (hm : ContDiffAt ℝ 1 M z)
      (hp : ∀ᶠ y in 𝓝 z, (M y).PosDef) (v : ℂ) :
      (vel M v z * vel M v z).trace.re = cartanSq (M z) (fderiv ℝ M z v) := by
    rw [cartanSq_hermitian _ _ (tangent_hermitian (hm.differentiableAt one_ne_zero)
      (hp.mono fun _ hy => hy.isHermitian) v),pow_two]
    rfl
  rw [MeasureTheory.integral_add (hi 1) (hi Complex.I)]
  simp only [rate,integral_rate h.self_of_nhds k.self_of_nhds,he K hk k,he H hh h,Hermitian.density]
  ring

end
end ZilberPink.Energy.Dirichlet.Comparison
