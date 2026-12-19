import ZilberPink.DirichletComplex
import ZilberPink.DirichletDual

/-!
# Conjugate velocities and accelerations of a Hermitian metric
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Matrix Hermitian
open scoped Topology Matrix.Norms.Frobenius ComplexOrder ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
  {x : E} {H F G : E → Mat r}

theorem MetricGerm.of_smooth (h : Smooth H x) (hp : ∀ᶠ y in 𝓝 x, (H y).PosDef) : MetricGerm H x := by
  refine ⟨h,?_,hp⟩
  filter_upwards [h,hp] with y hy hh
  have he : H⁻¹ = Ring.inverse ∘ H := funext fun z => nonsing_inv_eq_ringInverse (H z)
  rw [he]
  exact (contDiffAt_ringInverse ℝ hh.isUnit.unit).comp y hy

private def adjL (r : ℕ) : Mat r →L[ℝ] Mat r :=
  LinearMap.toContinuousLinearMap {
    toFun := Matrix.conjTranspose
    map_add' := conjTranspose_add
    map_smul' := fun c A => by simp }

theorem W_adj (v : E × E) (hf : Smooth F x) (he : ∀ᶠ y in 𝓝 x, (F y)ᴴ = G y) :
    (W v F x)ᴴ = W (bar v) G x :=
  W_anti (adjL r) (fun A => by change (Complex.I • A)ᴴ = -(Complex.I • Aᴴ); simp) v hf he

variable (h : MetricGerm H x) (v w : E × E)

include h in
theorem W_hermitian : (W v H x)ᴴ = W (bar v) H x :=
  W_adj v h.smooth (h.positive.mono fun _ hp => hp.isHermitian.eq)

include h in
theorem dual_speed : Dual (H x) (speed H v x) (speed H (bar v) x) :=
  Dual.of_inverse_mul h.positive.self_of_nhds.isHermitian h.unit (W_hermitian h v)

include h in
theorem dual_cov_speed :
    Dual (H x) (cov H v (speed H w) x) (cov H (bar v) (speed H (bar w)) x) := by
  have hh := h.positive.self_of_nhds.isHermitian
  have hd := W_adj v (h.smooth.W w) (h.near.mono fun _ k => W_hermitian k w)
  have hv := dual_speed h v
  have hw := dual_speed h w
  have he := ((hv.mul hw).add (hw.mul hv)).scale (1/2 : ℂ)
  rw [add_comm (speed H (bar w) x * _),show star (1/2 : ℂ) = 1/2 by simp] at he
  rw [cov_speed h,cov_speed h]
  exact (Dual.of_inverse_mul hh h.unit hd).sub he

end
end ZilberPink.Energy.Dirichlet
