import ZilberPink.DirichletCartan
import ZilberPink.ZVComplex

/-!
# Pullback by a real coordinate change

A Beltrami coefficient expresses the energy on the fixed
plane. The density includes the Jacobian of the motion.
-/

namespace ZilberPink.Energy.Dirichlet

open Matrix Hermitian Dilatation
open scoped Matrix.Norms.Frobenius ComplexOrder

noncomputable section

variable {r : ℕ}

private theorem components (f : ℂ →ₗ[ℝ] Mat r) (L : ℂ →L[ℝ] ℂ) :
    let A := f 1 - Complex.I • f Complex.I
    let B := f 1 + Complex.I • f Complex.I
    f (L 1) - Complex.I • f (L Complex.I) = linearCoeff L • A + star (antiCoeff L) • B ∧
      f (L 1) + Complex.I • f (L Complex.I) = antiCoeff L • A + star (linearCoeff L) • B := by
  have he (v : ℂ) : f v = (v.re:ℂ) • f 1 + (v.im:ℂ) • f Complex.I := by
    have h : v.re • (1:ℂ) + v.im • Complex.I = v := by
      simpa only [Complex.real_smul,mul_one] using Complex.re_add_im v
    conv_lhs => rw [← h,map_add,map_smul,map_smul]
    rfl
  dsimp only
  rw [he (L 1),he (L Complex.I)]
  constructor <;> apply Matrix.ext <;> intro i j <;> apply Complex.ext <;>
    simp [linearCoeff,antiCoeff,Complex.mul_re,Complex.mul_im] <;> ring

variable {H : ℂ → Mat r} {z : ℂ} {g : ℂ → ℂ}

theorem speed_comp (h : DifferentiableAt ℝ H (g z)) (hg : DifferentiableAt ℝ g z) :
    let L := fderiv ℝ g z
    let A := speed H hol (g z)
    let B := speed H (bar hol) (g z)
    speed (H ∘ g) hol z = linearCoeff L • A + star (antiCoeff L) • B ∧
      speed (H ∘ g) (bar hol) z = antiCoeff L • A + star (linearCoeff L) • B := by
  let f : ℂ →ₗ[ℝ] Mat r := {
    toFun := fun a => (H (g z))⁻¹ * fderiv ℝ H (g z) a
    map_add' := fun _ _ => by rw [map_add,mul_add]
    map_smul' := fun _ _ => by rw [map_smul,mul_smul_comm]; rfl }
  simp only [speed_hol,speed_anti,D,(h.hasFDerivAt.comp z hg.hasFDerivAt).fderiv,Function.comp_apply]
  exact components f (fderiv ℝ g z)

private theorem transformed (a c : ℂ) (A B : Mat r) :
    let U := a • A + star (c*a) • B
    let V := (c*a) • A + star a • B
    trPair (U - star c • V) (V - c • U) / (1-c*star c) =
      (1-c*star c)*a*star a*trPair A B := by
  dsimp only
  rw [star_mul]
  have he : a • A + (star a * star c) • B - star c • ((c*a) • A + star a • B) =
      ((1-c*star c)*a) • A := by module
  have hf : (c*a) • A + star a • B - c • (a • A + (star a * star c) • B) =
      ((1-c*star c)*star a) • B := by module
  rw [he,hf,trPair_smul,trPair_comm,trPair_smul,trPair_comm B A]
  by_cases hn : 1-c*star c = 0
  · rw [hn,div_zero,zero_mul,zero_mul,zero_mul]
  apply (div_eq_iff hn).mpr
  ring

theorem density_comp (h : MetricGerm H (g z)) (hg : DifferentiableAt ℝ g z) {μ : ℂ → ℂ}
    (he : antiCoeff (fderiv ℝ g z) = μ z * linearCoeff (fderiv ℝ g z)) :
    (density (H ∘ g) μ hol z).re = (fderiv ℝ g z).det * Hermitian.density H (g z) := by
  let L := fderiv ℝ g z
  let a := linearCoeff L
  let c := μ z
  have hd : (L.det:ℂ) = (1-c*star c)*a*star a := by
    rw [det_coeff,he,Complex.ofReal_sub,Complex.sq_norm,Complex.sq_norm,← Complex.mul_conj,← Complex.mul_conj]
    change a * star a - (c*a)*star (c*a) = _
    rw [star_mul]
    ring
  obtain ⟨h₁,h₂⟩ := speed_comp h.smooth.diff hg
  rw [density_eq_pair,h₁,h₂,he,transformed,← hd,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact congrArg (L.det * ·) (area_eq_density h)

end
end ZilberPink.Energy.Dirichlet
