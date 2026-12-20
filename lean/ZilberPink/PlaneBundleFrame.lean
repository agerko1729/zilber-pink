import ZilberPink.PlaneBundle
import ZilberPink.ADCMeromorphic

/-!
# Global frames, holomorphic in the plane and meromorphic at infinity
-/

namespace ZilberPink.Coordinates.PlaneBundle

open Function Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {F : ℂ → Mat r} {z : ℂ}

theorem analytic_det (h : AnalyticAt ℂ F z) : AnalyticAt ℂ (fun t => (F t).det) z := by
  simp_rw [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun _ _ => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp h _) _)

theorem mero_det (h : ∀ i j, MeromorphicAt (fun t => F t i j) z) :
    MeromorphicAt (fun t => (F t).det) z := by
  simp_rw [Matrix.det_apply']
  exact MeromorphicAt.fun_sum fun _ _ => (MeromorphicAt.const _ _).mul
    (MeromorphicAt.fun_prod fun _ _ => h _ _)

theorem mero_inv (h : ∀ i j, MeromorphicAt (fun t => F t i j) z) (i j : Fin r) :
    MeromorphicAt (fun t => (F t)⁻¹ i j) z := by
  have hh : MeromorphicAt (fun t => (F t).adjugate i j) z := by
    simp_rw [Matrix.adjugate_apply]
    apply mero_det
    intro u v
    simp_rw [Matrix.updateRow_apply]
    by_cases he : u = j
    · simp only [if_pos he]; exact MeromorphicAt.const _ _
    · simp only [if_neg he]; exact h u v
  simp_rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact (mero_det h).inv.mul hh

theorem large_inv (R : ℝ) : ∀ᶠ z : ℂ in 𝓝[≠] 0, R < ‖z⁻¹‖ :=
  (tendsto_norm_cobounded_atTop.comp tendsto_inv₀_nhdsNE_zero).eventually (eventually_gt_atTop R)

namespace Atlas

variable (A : Atlas r)

structure Frame where
  F : ℂ → Mat r
  basis : ∀ z, (F z).det ≠ 0
  analytic : ∀ i z, z ∈ A.U i → AnalyticAt ℂ (fun t => (A.B i t)⁻¹ * F t) z
  mero : ∀ i j, MeromorphicAt (fun t : ℂ => ((A.B A.last t⁻¹)⁻¹ * F t⁻¹) i j) 0
  mero_inv : ∀ i j, MeromorphicAt (fun t : ℂ => ((F t⁻¹)⁻¹ * A.B A.last t⁻¹) i j) 0

theorem exterior_inv : ∀ᶠ z : ℂ in 𝓝[≠] 0, z⁻¹ ∈ A.U A.last :=
  (large_inv A.exterior.choose).mono fun _ hz => A.exterior.choose_spec _ hz

def RegularSection (f : ℂ → Vec r) : Prop :=
  A.Holomorphic f ∧ ∀ i, MeromorphicAt (fun t : ℂ => A.coord A.last f t⁻¹ i) 0

theorem regularSection_of_growth {f : ℂ → Vec r} (hf : A.Holomorphic f) (hg : A.PolynomialGrowth f) :
    A.RegularSection f := by
  obtain ⟨n,R,C,hC⟩ := hg
  refine ⟨hf,fun i => Fuchsian.PowerBoundAt.meromorphicAt ⟨n,C,?_⟩ ?_⟩
  · filter_upwards [large_inv R,self_mem_nhdsWithin] with z hz hn
    have h := (norm_le_pi_norm (A.coord A.last f z⁻¹) i).trans (hC z⁻¹ hz)
    rw [norm_inv,inv_pow,← div_eq_mul_inv] at h
    rw [sub_zero,mul_comm]
    exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hn) n)).mp h
  filter_upwards [A.exterior_inv,self_mem_nhdsWithin] with z hz hn
  exact ((analyticAt_pi_iff.mp (hf A.last z⁻¹ hz) i).comp (analyticAt_id.inv hn)).differentiableAt

end Atlas
end
end ZilberPink.Coordinates.PlaneBundle
