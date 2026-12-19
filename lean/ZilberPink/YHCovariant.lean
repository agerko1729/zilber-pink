import ZilberPink.YHFrame
import ZilberPink.YHGradient

/-!
# Calculating the same energy in two markings
-/

namespace ZilberPink.Energy.Hermitian

open Matrix Filter
open scoped Topology Matrix.Norms.Elementwise ComplexOrder

variable {r : ℕ} {H H' : ℂ → Mat r} {z : ℂ}

theorem density_congr (h : H =ᶠ[𝓝 z] H') : density H z = density H' z := by
  rw [density, density, h.eq_of_nhds, h.fderiv_eq]

theorem density_pull {A : Mat r} (ha : IsUnit A.det) (hh : (H z).PosDef)
    (hd : DifferentiableAt ℝ H z) : density (pull A ∘ H) z = density H z := by
  have h (u : ℂ) : cartanSq ((pull A ∘ H) z) (fderiv ℝ (pull A ∘ H) z u) =
      cartanSq (H z) (fderiv ℝ H z u) := by
    have he : fderiv ℝ (pull A ∘ H) z u = pull A (fderiv ℝ H z u) :=
      DFunLike.congr_fun ((pull A).hasFDerivAt.comp z hd.hasFDerivAt).fderiv u
    exact (congrArg _ he).trans (cartanSq_pull ha hh _)
  exact congrArg₂ (· + ·) (h 1) (h Complex.I)

noncomputable def adjoint (r : ℕ) : Mat r →L[ℝ] Mat r :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose
      map_add' := conjTranspose_add
      map_smul' := by intros; simp }

theorem tangent_hermitian (hd : DifferentiableAt ℝ H z)
    (hh : ∀ᶠ x in 𝓝 z, (H x).IsHermitian) (u : ℂ) : (fderiv ℝ H z u).IsHermitian := by
  have he : (adjoint r ∘ H) =ᶠ[𝓝 z] H := hh
  have hf : (adjoint r).comp (fderiv ℝ H z) = fderiv ℝ H z :=
    ((adjoint r).hasFDerivAt.comp z hd.hasFDerivAt).fderiv.symm.trans he.fderiv_eq
  exact DFunLike.congr_fun hf u

end ZilberPink.Energy.Hermitian
