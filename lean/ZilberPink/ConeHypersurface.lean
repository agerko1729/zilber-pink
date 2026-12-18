import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.MvPolynomial
import ZilberPink.ConeProjectionDefs

/-!
# Polynomial separation along lines

A positive-degree homogeneous hypersurface meets every affine
line parallel to a vector outside it. We use the scaling law
only on nonzero scalars.
-/

namespace ZilberPink.Coordinates.Cone

open MvPolynomial Filter
open scoped Topology

variable {n d : ℕ}

/-- Pull a polynomial back along a linear map of coordinate spaces. -/
theorem linear_pullback (L : Vec n →ₗ[ℂ] Vec d) (p : MvPolynomial (Fin d) ℂ) :
    ∃ q : MvPolynomial (Fin n) ℂ, ∀ y, eval y q = eval (L y) p := by
  let g := fun i => ∑ j, C (LinearMap.toMatrix' L i j) * X j
  refine ⟨eval₂ C g p, fun y => ?_⟩
  rw [eval₂_comp_left]
  have h₁ : (eval y).comp C = RingHom.id ℂ := by ext; simp
  have h₂ : (eval y) ∘ g = L y := by
    rw [← LinearMap.toMatrix'_mulVec L y]
    funext i
    simp [g, Matrix.mulVec, dotProduct]
  rw [h₁, h₂]
  rfl

private theorem line_polynomial (p : MvPolynomial (Fin n) ℂ) (y v : Vec n) :
    ∃ q : Polynomial ℂ, ∀ z, q.eval z = eval (y + z • v) p := by
  let g := fun i => Polynomial.C (y i) + Polynomial.X * Polynomial.C (v i)
  refine ⟨eval₂ Polynomial.C g p, fun z => ?_⟩
  change Polynomial.evalRingHom z (eval₂ _ _ p) = _
  rw [eval₂_comp_left]
  have h₁ : (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id ℂ := by ext; simp
  have h₂ : (Polynomial.evalRingHom z) ∘ g = y + z • v := by
    funext i
    simp [g]
    exact mul_comm _ _
  rw [h₁, h₂]
  rfl

/-- A root-free restriction would be constant. Rescaling the line
and passing to the limit would force vanishing at its direction. -/
theorem ContainsHypersurface.meets_line {S : Set (Vec n)} (h : ContainsHypersurface S)
    {v : Vec n} (hv : v ∉ S) (y : Vec n) : ∃ z : ℂ, y + z • v ∈ S := by
  obtain ⟨p, N, hN, hs, hp⟩ := h
  obtain ⟨q, hq⟩ := line_polynomial p y v
  by_cases hd : q.natDegree = 0
  · have he : (fun a : ℂ => eval (v + a • y) p) =ᶠ[𝓝[≠] 0]
        (fun a => a ^ N * q.coeff 0) := by
      filter_upwards [self_mem_nhdsWithin] with a ha
      have ha' : a ≠ 0 := ha
      have hy : v + a • y = a • (y + a⁻¹ • v) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ ha', one_smul, add_comm]
      rw [hy, hs _ _ ha', ← hq]
      conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.eval_C]
    have hc : Continuous (fun a : ℂ => eval (v + a • y) p) :=
      p.continuous_eval.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hc' : Continuous (fun a : ℂ => a ^ N * q.coeff 0) := by fun_prop
    have hz := tendsto_nhds_unique_of_eventuallyEq ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
      ((hc'.tendsto 0).mono_left nhdsWithin_le_nhds) he
    have hv' : eval v p = 0 := by simpa [zero_pow hN.ne'] using hz
    exact (hv (hp hv')).elim
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_root q (Polynomial.degree_ne_of_natDegree_ne hd)
    exact ⟨z, hp ((hq z).symm.trans hz)⟩

end ZilberPink.Coordinates.Cone
