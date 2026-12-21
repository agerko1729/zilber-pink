import ZilberPink.BKUSymmetryEquation
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# A fixed infinitesimal symmetry in a varying frame

Suppose the connection is a multiple of Y modulo filtration-preserving
matrices. Subtracting a scalar primitive times Y from X then gives
a commutator equation with filtration-preserving coefficients.
-/

namespace ZilberPink.Fuchsian.CurveSymmetry

open Filter Coordinates Metric
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {x : ℂ} {X Y A : ℂ → Mat r} {u v : ℂ → ℂ}

private theorem exists_primitive (h : AnalyticAt ℂ u x) :
    ∃ g, AnalyticAt ℂ g x ∧ g x = 0 ∧ ∀ᶠ t in 𝓝 x, HasDerivAt g (u t) t := by
  obtain ⟨s,hs,he⟩ := Metric.mem_nhds_iff.mp h.eventually_analyticAt
  have hu : DifferentiableOn ℂ u (ball x s) := fun t ht => (he ht).differentiableAt.differentiableWithinAt
  obtain ⟨g,h₀,hg⟩ := hu.isExactOn_ball.with_val_at x 0
  have hd : DifferentiableOn ℂ g (ball x s) := fun t ht => (hg t ht).differentiableAt.differentiableWithinAt
  exact ⟨g,hd.analyticAt (ball_mem_nhds _ hs),h₀,Filter.mem_of_superset (ball_mem_nhds _ hs) hg⟩

theorem line_equation (a : Fin r → ℤ)
    (hX : AnalyticAt ℂ X x) (hY : AnalyticAt ℂ Y x) (hA : AnalyticAt ℂ A x)
    (hu : AnalyticAt ℂ u x) (hv : AnalyticAt ℂ v x)
    (hx : X x ∈ parabolicSpace a 1)
    (hdX : ∀ᶠ t in 𝓝 x, HasDerivAt X (A t * X t - X t * A t) t)
    (hdY : ∀ᶠ t in 𝓝 x, HasDerivAt Y (A t * Y t - Y t * A t) t)
    (hb : ∀ᶠ t in 𝓝 x, A t - u t • Y t ∈ parabolicSpace a 1)
    (hc : ∀ᶠ t in 𝓝 x, Y t * X t - X t * Y t - v t • Y t ∈ parabolicSpace a 1) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g x ∧ g x = 0 ∧ ∀ᶠ t in 𝓝 x, X t - g t • Y t ∈ parabolicSpace a 1 := by
  obtain ⟨g,hg,h₀,hd⟩ := exists_primitive (hu.fun_mul hv)
  let Z := fun t => X t - g t • Y t
  let B := fun t => A t - u t • Y t
  let F := fun t => u t • (Y t * X t - X t * Y t - v t • Y t)
  have hZ : AnalyticAt ℂ Z x := hX.sub (hg.smul hY)
  have hB : AnalyticAt ℂ B x := hA.sub (hu.smul hY)
  have hF : AnalyticAt ℂ F x := hu.smul (((hY.mul hX).sub (hX.mul hY)).sub (hv.smul hY))
  have hz : Z x ∈ parabolicSpace a 1 := by simpa only [Z,h₀,zero_smul,sub_zero] using hx
  have hf : ∀ᶠ t in 𝓝 x, F t ∈ parabolicSpace a 1 :=
    hc.mono fun t ht => (parabolicSpace a 1).smul_mem (u t) ht
  refine ⟨g,hg,h₀,parabolic_equation a hZ hB hF hz hb hf ?_⟩
  filter_upwards [hdX,hdY,hd] with t h₁ h₂ h₃
  apply (h₁.sub (h₃.smul h₂)).congr_deriv
  simp only [B,F,mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,smul_sub,smul_smul]
  module

end
end ZilberPink.Fuchsian.CurveSymmetry
