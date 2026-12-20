import ZilberPink.HiggsScalarMatrix
import ZilberPink.HiggsScalarExtension
import ZilberPink.HiggsGermConnection

/-!
# Infinitesimal changes of basis

A field derivative on the coefficients of a horizontal
isomorphism induces an inhomogeneous horizontal equation.
-/

namespace ZilberPink.ArithmeticDerivation

open Coordinates Matrix Filter Fuchsian
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {δ : ArithmeticDerivation} {F G : ℂ → Mat r} {t : ℂ}

def logMatrix (δ : ArithmeticDerivation) (T : Mat r) := δ.mat T * T⁻¹

theorem logMatrix_mul {A B : Mat r} (hB : B.det ≠ 0) :
    δ.logMatrix (A*B) = δ.logMatrix A + A * δ.logMatrix B * A⁻¹ := by
  simp only [logMatrix,mat_mul,Matrix.mul_inv_rev,add_mul,mul_assoc,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hB)]

def ratio (F G : ℂ → Mat r) (t : ℂ) := G t * (F t)⁻¹

theorem MatrixFirst.ratio_eq (h : MatrixFirst δ F G t) (ht : IsAlgebraic ℚ t) :
    ratio F G t = δ.logMatrix (F t) := by rw [ratio,logMatrix,h.eval ht]

theorem MatrixFirst.ratio_smooth (h : MatrixFirst δ F G t) (hd : (F t).det ≠ 0) :
    DifferentiableAt ℂ (ratio F G) t :=
  (h.variation.hasDerivAt.fun_mul (inverse_derivative h.smooth.hasDerivAt hd)).differentiableAt

private theorem conjugate_algebra (A B R S X : Mat r) (hu : IsUnit R.det) :
    (X * R + A * S - S * B) * R⁻¹ + S * (-R⁻¹ * (A*R-R*B) * R⁻¹) =
      A * (S * R⁻¹) - (S * R⁻¹)*A + X := by
  simp only [add_mul,sub_mul,mul_sub,mul_neg,neg_mul,mul_assoc,mul_nonsing_inv _ hu,
    nonsing_inv_mul_cancel_left _ _ hu,mul_one]
  abel

theorem MatrixFirst.ratio_deriv (h : MatrixFirst δ F G t) (ht : IsAlgebraic ℚ t)
    {A B : Mat r} (he : HasDerivAt F (A * F t - F t * B) t)
    (hb : δ.mat B = 0) (hd : (F t).det ≠ 0) :
    deriv (ratio F G) t = A * ratio F G t - ratio F G t * A + δ.mat A := by
  have hk : deriv G t = δ.mat (A * F t - F t * B) := (h.derivative ht).symm.trans (congrArg δ.mat he.deriv)
  rw [mat_sub,mat_mul,mat_mul,h.eval ht,hb,mul_zero,add_zero] at hk
  have hg := (h.variation.hasDerivAt.congr_deriv hk).fun_mul (inverse_derivative he hd)
  exact hg.deriv.trans (conjugate_algebra _ _ _ _ _ (isUnit_iff_ne_zero.mpr hd))

theorem mat_lower {a : Fin r → ℤ} {T : Mat r} {p : ℤ} (h : T ∈ endFiltration a 1 p) :
    δ.mat T ∈ endFiltration a 1 p := by
  rw [mem_endFiltration_iff (by simp)] at h ⊢
  change (∀ i j, a i < a j + p → ((1:Mat r)⁻¹ * T * 1) i j = 0) at h
  change ∀ i j, a i < a j + p → ((1:Mat r)⁻¹ * δ.mat T * 1) i j = 0
  simp only [inv_one,one_mul,mul_one] at h ⊢
  intro i j hi
  simp only [mat,h i j hi,map_zero]

theorem lower_of_dense {a : Fin r → ℤ} {p : ℤ} (ht : ContinuousAt F t)
    (h : ∀ᶠ s in 𝓝 t, IsAlgebraic ℚ s → F s ∈ endFiltration a 1 p) : F t ∈ endFiltration a 1 p := by
  have he (T : Mat r) : T ∈ endFiltration a 1 p ↔ (∀ i j, a i < a j + p → T i j = 0) := by
    rw [mem_endFiltration_iff (by simp)]
    change (∀ i j, a i < a j + p → ((1:Mat r)⁻¹*T*1) i j = 0) ↔ _
    simp only [inv_one,one_mul,mul_one]
  refine (he _).mpr fun i j hij => ?_
  exact eq_of_dense ((LogDegree.entry i j).continuous.continuousAt.comp ht) continuousAt_const
    (h.mono fun _ h' ha => (he _).mp (h' ha) i j hij)

end
end ZilberPink.ArithmeticDerivation
