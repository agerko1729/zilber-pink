import ZilberPink.ABQIntegral
import ZilberPink.ABQVolume
import Mathlib.LinearAlgebra.Basis.Submodule

/-!
# Logarithmic volume of the integral polynomial lattice

Any complex linear identification with a Hermitian space
is allowed. The hypothesis bounds the images of the
monomials in that norm.
-/

namespace ZilberPink.Coordinates.Jets

open Module Set Submodule
noncomputable section

variable {r q : ℕ} (G : Set (Mat r)) (d : ℕ)
    (b : Basis (Fin q) ℂ (groupPolynomials G d)) (hb : span ℤ (range b) = integralPolynomials G d)

include hb in
theorem mem_integralPolynomials_iff (v : groupPolynomials G d) :
    v ∈ integralPolynomials G d ↔ ∀ i, ∃ t : ℤ, (t:ℂ) = b.repr v i := by
  rw [← hb]
  exact b.mem_span_iff_repr_mem ℤ _

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

include hb in
theorem log_volume_le (e : groupPolynomials G d ≃ₗ[ℂ] E) (o : OrthonormalBasis (Fin q) ℂ E)
    {k D : ℝ} (hk : 1 < k) (hm : ∀ i, ‖e (monomialOn G d i)‖ ≤ k^D) :
    Real.log ‖o.toBasis.det (b.map e)‖ / Real.log k ≤ D*q := by
  let v := e.toLinearMap ∘ monomialOn G d
  have hv : span ℂ (range v) = ⊤ := by
    rw [show v = e.toLinearMap ∘ monomialOn G d from rfl,range_comp,span_image,
      span_monomialOn,Submodule.map_top]
    exact e.range
  apply DyadicOrbit.log_volume_le o (b.map e) v hv _ hk hm
  intro i j
  change ∃ t : ℤ, (t:ℂ) = b.repr (e.symm (e (monomialOn G d i))) j
  rw [e.symm_apply_apply]
  exact (mem_integralPolynomials_iff G d b hb _).mp (subset_span (mem_range_self i)) j

end
end ZilberPink.Coordinates.Jets
