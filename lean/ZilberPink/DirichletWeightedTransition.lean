import ZilberPink.DirichletWeightedSampling
import ZilberPink.DirichletWeightedData

/-!
# Compatibility of the averaging operation with flat frames
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Matrix Hermitian Filter Set
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Frobenius
noncomputable section

variable {t z : ℂ} {r : ℕ} {H F : Point → Mat r} {A B : Mat r}

theorem arithmetic_apply (c : ℂ) (H : Point → Mat r) (s : ℝ) (t z : ℂ) :
    arithmetic c T H (s,t,z) = (1/4:ℝ) •
      ((1+s*c.re) • H (t+s • (1:ℂ),z) + (1-s*c.re) • H (t-s • (1:ℂ),z) +
       (1-s*c.im) • H (t+s • Complex.I,z) + (1+s*c.im) • H (t-s • Complex.I,z)) := by
  simp only [arithmetic,mesh,sides,branch,Pi.smul_apply,Pi.add_apply,T,par,hol,Prod.smul_mk,
    Prod.mk_add_mk,Prod.neg_mk,neg_neg,neg_zero,smul_zero,zero_mul,add_zero,smul_neg,← sub_eq_add_neg]
  module

theorem arithmetic_change (h : ∀ u, F (u,z) = A * H (u,z) * B) (c : ℂ) (s : ℝ) :
    arithmetic c T F (s,t,z) = A * arithmetic c T H (s,t,z) * B := by
  simp only [arithmetic_apply,h,mul_smul_comm,smul_mul_assoc,mul_add,add_mul]

theorem average_change (ha : IsUnit A.det) (hb : IsUnit B.det)
    (h : ∀ u, F (u,z) = A * H (u,z) * B) (c : ℂ) (s : ℝ) :
    average c T F (s,t,z) = A * average c T H (s,t,z) * B := by
  have he (u : ℂ) : F⁻¹ (u,z) = B⁻¹ * H⁻¹ (u,z) * A⁻¹ := by
    rw [Pi.inv_apply,Pi.inv_apply,h,Matrix.mul_inv_rev,Matrix.mul_inv_rev,mul_assoc]
  simp only [average,Pi.smul_apply,Pi.add_apply,Pi.inv_apply,arithmetic_change h,arithmetic_change he,
    Matrix.mul_inv_rev,nonsing_inv_nonsing_inv _ ha,nonsing_inv_nonsing_inv _ hb,
    mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_assoc]

theorem sampled_fixed (h : MetricGerm H (t,z)) (hf : ∀ᶠ s in 𝓝 t, H (s,z) = H (t,z)) (c : ℂ) :
    ∀ᶠ u in 𝓝 0, sampledMean c t H (u,z) = sampledMean c t H (0,z) := by
  have he (v : ℂ) : ∀ᶠ u : ℂ in 𝓝 0, H (t+u.re • v,z) = H (t,z) := by
    have ht := (show Continuous (fun u : ℂ => t+u.re • v) by fun_prop).tendsto 0
    simp only [Complex.zero_re,zero_smul,add_zero] at ht
    exact ht.eventually hf
  filter_upwards [he 1,he (-1),he Complex.I,he (-Complex.I)] with u h1 h2 h3 h4
  simp only [smul_neg,← sub_eq_add_neg] at h2 h4
  have hv : arithmetic c T H (u.re,t,z) = H (t,z) := by
    rw [arithmetic_apply,h1,h2,h3,h4]
    module
  have hw : arithmetic c T H⁻¹ (u.re,t,z) = (H (t,z))⁻¹ := by
    simp only [arithmetic_apply,Pi.inv_apply,h1,h2,h3,h4]
    module
  rw [sampled_zero h c]
  simp only [sampledMean,Function.comp_apply,sample,average,Pi.smul_apply,Pi.add_apply,Pi.inv_apply,hv,hw,
    nonsing_inv_nonsing_inv _ h.unit]
  module

namespace Trials

variable {K : Set ℂ} (P : Trials r K t)

def FixedTransitions : Prop :=
  ∀ z ∈ K, ∀ᶠ w in 𝓝 z, ∃ A B : Mat r, IsUnit A.det ∧ IsUnit B.det ∧
    ∀ᶠ y in 𝓝 w, ∀ s : ℂ, P.H w (s,y) = A * P.H z (s,y) * B

def sampled (hp : P.FixedTransitions) (c : ℂ) : Trials r K 0 where
  H := fun z => sampledMean c t (P.H z)
  μ := fun _ => 0
  compact := P.compact
  null := P.null
  metric := fun z hz => sampled_metric (P.metric z hz) c
  beltrami := fun _ _ => Centered.of_holo (Smooth.const _) rfl (.of_forall fun _ => differentiableAt_const _)
  transition := by
    intro z hz
    filter_upwards [continuous_snd.continuousAt.tendsto.eventually (hp z hz)] with x hx
    obtain ⟨A,B,hA,hB,he⟩ := hx
    refine ⟨A,B,hA,hB,?_⟩
    filter_upwards [continuous_snd.continuousAt.tendsto.eventually he] with y hy
    exact average_change hA hB hy c y.1.re
  boundary := fun z hz => sampled_fixed (P.metric z (P.compact.isClosed.frontier_subset hz)) (P.boundary z hz) c

end Trials
end
end ZilberPink.Energy.Dirichlet.Weighted
