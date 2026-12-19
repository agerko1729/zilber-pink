import ZilberPink.WeilDiskSlope
import ZilberPink.WeilDiskCartan
import ZilberPink.WeilDiskForm

/-!
# Uniform infinitesimal estimate on the horizontal disk

The Cartan speed is bounded independently of the weights, labels
and polarization, with a constant chosen for the rank.
-/

namespace ZilberPink.Coordinates.DiskMetric

open Matrix Filter Set
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : ℂ → Mat r} {R δ : ℝ}

open Energy.Hermitian
open scoped Matrix.Norms.Elementwise ComplexOrder

theorem exists_complex_slope (r : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (H : ℂ → Mat r),
      OnDisk w a Q H (1/2) → ∀ᶠ z in 𝓝 0, ∀ v : Vec r,
        |sq w a Q (H z) v - sq w a Q (H 0) v| ≤ L*‖z‖*sq w a Q (H 0) v := by
  obtain ⟨L,hL,h⟩ := exists_real_slope r
  refine ⟨L,hL,fun w a Q H hh => ?_⟩
  have hb := hh.center (by norm_num)
  filter_upwards [h w a Q H hh,hh 0 (by norm_num)] with z hz h₀ v
  have ht (u : Fin r → ℝ) : star (fun i => (u i : ℂ)) = (fun i => (u i : ℂ)) := by ext; simp
  have h₁ := abs_le.mp (hz _ (ht fun i => (v i).re))
  have h₂ := abs_le.mp (hz _ (ht fun i => (v i).im))
  rw [sq_re_im h₀.1 v,sq_re_im hb v,abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem exists_cartan_bound (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (H : ℂ → Mat r),
      OnDisk w a Q H (1/2) → ∀ u : ℂ,
        cartanSq (weilForm w a Q (H 0)) (fderiv ℝ (fun z => weilForm w a Q (H z)) 0 u) ≤ C*‖u‖^2 := by
  obtain ⟨L,hL,h⟩ := exists_complex_slope r
  refine ⟨(r+1)*L^2,by positivity,fun w a Q H hh u => ?_⟩
  let F := fun z => weilForm w a Q (H z)
  have h₀ := hh 0 (by norm_num)
  have hd : DifferentiableAt ℝ F 0 := (analyticAt_weil h₀).differentiableAt
  have hb := hh.center (by norm_num)
  have hv (v : Vec r) : |qForm v (fderiv ℝ F 0 u)| ≤ (L*‖u‖)*qForm v (F 0) := by
    let f := qForm v ∘ F
    have he : fderiv ℝ f 0 u = qForm v (fderiv ℝ F 0 u) :=
      DFunLike.congr_fun ((qForm v).hasFDerivAt.comp 0 hd.hasFDerivAt).fderiv u
    have hp : ‖fderiv ℝ f 0‖ ≤ L * qForm v (F 0) := by
      refine norm_fderiv_le_of_lip' ℝ (mul_nonneg hL.le (sq_nonneg hb v)) ?_
      filter_upwards [h w a Q H hh] with z hz
      rw [Real.norm_eq_abs,sub_zero,mul_right_comm]
      exact hz v
    rw [← he,← Real.norm_eq_abs,mul_right_comm]
    exact ((fderiv ℝ f 0).le_opNorm u).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  have ha := tangent_hermitian hd (h₀.mono fun _ ht => (weil_posDef ht.1).isHermitian) u
  refine (cartanSq_le_of_qForm (weil_posDef hb) ha hv).trans ?_
  rw [mul_pow,← mul_assoc]
  gcongr
  linarith

end ZilberPink.Coordinates.DiskMetric
