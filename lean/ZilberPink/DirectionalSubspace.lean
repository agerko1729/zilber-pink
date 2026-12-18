import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Projection
import ZilberPink.Hodge

/-!
# Matrix derivatives and a fixed complex subspace

Directional derivatives are taken along real lines. Projecting onto
a complement reduces the subspace condition to vanishing of the
real differential. On an open preconnected domain this makes the
projection constant.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology Matrix.Norms.Elementwise

variable {r d : ℕ} {C : Vec d → Mat r} {U : Set (Vec d)} {t x : Vec d}

/-- Entrywise derivative along the real line with velocity `v`. -/
noncomputable def speed (C : Vec d → Mat r) (t v : Vec d) : Mat r :=
  fun i j => deriv (fun s : ℝ => C (t + s • v) i j) 0

private theorem matrix_diff (h : ∀ i j, DifferentiableAt ℝ (fun y => C y i j) t) :
    DifferentiableAt ℝ C t := by
  change DifferentiableAt ℝ (fun y i j => C y i j) t
  exact differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr (h i)

theorem speed_eq_fderiv (h : ∀ i j, DifferentiableAt ℝ (fun y => C y i j) t) (v : Vec d) :
    speed C t v = fderiv ℝ C t v := by
  have hv : HasDerivAt (fun s : ℝ => t + s • v) v 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add t
  have hh := (matrix_diff h).hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (by simp)
  change HasDerivAt (fun (s : ℝ) i j => C (t + s • v) i j) (fun i j => fderiv ℝ C t v i j) 0 at hh
  ext i j
  exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp hh i) j).deriv

variable (L : Submodule ℂ (Mat r))

private theorem exists_real_projection :
    ∃ P : Mat r →L[ℝ] Mat r, ∀ X, P X = 0 ↔ X ∈ L := by
  obtain ⟨N, hN⟩ := L.exists_isCompl
  let P := LinearMap.toContinuousLinearMap (N.projection L hN.symm)
  exact ⟨P.restrictScalars ℝ, fun _ => Submodule.projection_apply_eq_zero_iff hN.symm⟩

/-- A matrix function landing in a subspace has all its directional
derivatives in that subspace. -/
theorem speed_mem (ho : IsOpen U)
    (hd : ∀ t ∈ U, ∀ i j, DifferentiableAt ℝ (fun y => C y i j) t)
    (hL : ∀ t ∈ U, C t ∈ L) (ht : t ∈ U) (v : Vec d) : speed C t v ∈ L := by
  obtain ⟨P, hP⟩ := exists_real_projection L
  have he : P ∘ C =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [ho.mem_nhds ht] with y hy
    exact (hP _).mpr (hL y hy)
  have hf : HasFDerivAt (P ∘ C) (P.comp (fderiv ℝ C t)) t :=
    P.hasFDerivAt.comp t (matrix_diff (hd t ht)).hasFDerivAt
  have hz : P.comp (fderiv ℝ C t) = 0 :=
    hf.unique ((hasFDerivAt_const (0 : Mat r) t).congr_of_eventuallyEq he)
  rw [speed_eq_fderiv (hd t ht), ← hP]
  exact DFunLike.congr_fun hz v

/-- If every directional derivative lands in a subspace, differences
of any two values on the open preconnected domain belong to it. -/
theorem sub_mem_of_speed_mem (ho : IsOpen U) (hc : IsPreconnected U)
    (hd : ∀ t ∈ U, ∀ i j, DifferentiableAt ℝ (fun y => C y i j) t)
    (hL : ∀ t ∈ U, ∀ v, speed C t v ∈ L) (ht : t ∈ U) (hx : x ∈ U) : C t - C x ∈ L := by
  obtain ⟨P, hP⟩ := exists_real_projection L
  have hf (y : Vec d) (hy : y ∈ U) : HasFDerivAt (P ∘ C) (0 : Vec d →L[ℝ] Mat r) y := by
    have hz : P.comp (fderiv ℝ C y) = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      change P (fderiv ℝ C y v) = 0
      rw [← speed_eq_fderiv (hd y hy)]
      exact (hP _).mpr (hL y hy v)
    rw [← hz]
    exact P.hasFDerivAt.comp y (matrix_diff (hd y hy)).hasFDerivAt
  rw [← hP, map_sub, sub_eq_zero]
  exact ho.is_const_of_fderiv_eq_zero hc
    (fun y hy => (hf y hy).differentiableAt.differentiableWithinAt) (fun y hy => (hf y hy).fderiv)
    ht hx

end ZilberPink.Coordinates
