import ZilberPink.GenericSystem
import ZilberPink.BracketCore

/-!
# The local linear system for Maurer–Cartan lifts

In local coordinates its matrix is Ψ⁻¹ dΨ. A full rank
minor at the center works locally whenever the rank does
not increase. The right-hand side is a constant matrix.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {r d : ℕ} (Ψ : Vec d → Mat r)

noncomputable def derivativeAt (z : Vec d) : Vec d →ₗ[ℂ] Mat r where
  toFun v i j := fderiv ℂ (fun x => Ψ x i j) z v
  map_add' _ _ := by ext i j; exact map_add _ _ _
  map_smul' _ _ := by ext i j; exact map_smul _ _ _

noncomputable def markingForm (z : Vec d) : Vec d →ₗ[ℂ] (Fin r × Fin r → ℂ) where
  toFun v ij := ((Ψ z)⁻¹ * derivativeAt Ψ z v) ij.1 ij.2
  map_add' _ _ := by ext; simp only [map_add, mul_add, Matrix.add_apply, Pi.add_apply]
  map_smul' _ _ := by ext; simp only [map_smul, mul_smul_comm, Matrix.smul_apply,
    Pi.smul_apply, RingHom.id_apply]

noncomputable def markingMatrix (z : Vec d) : Matrix (Fin r × Fin r) (Fin d) ℂ :=
  LinearMap.toMatrix' (markingForm Ψ z)

variable {Ψ}

theorem markingMatrix_analytic (ha : ∀ i j, AnalyticAt ℂ (fun t => Ψ t i j) 0)
    (h₀ : Ψ 0 = 1) (i : Fin r × Fin r) (j : Fin d) :
    AnalyticAt ℂ (fun t => markingMatrix Ψ t i j) 0 := by
  have h (v : Vec d) (i j : Fin r) : AnalyticAt ℂ (fun t => derivativeAt Ψ t v i j) 0 :=
    ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (ha i j).fderiv
  simp only [markingMatrix, LinearMap.toMatrix'_apply]
  exact analytic_mul_frame (analytic_inverse_frame ha (by simp [h₀])) (h _) i.1 i.2

theorem markingMatrix_mulVec_iff {z v : Vec d} {A : Mat r} (hz : (Ψ z).det ≠ 0) :
    (markingMatrix Ψ z).mulVec v = (fun ij => A ij.1 ij.2) ↔
      derivativeAt Ψ z v = Ψ z * A := by
  rw [markingMatrix, LinearMap.toMatrix'_mulVec]
  have hu := isUnit_iff_ne_zero.mpr hz
  constructor
  · intro h
    have he : (Ψ z)⁻¹ * derivativeAt Ψ z v = A := by
      ext i j
      exact congrFun h (i, j)
    rw [← he, Matrix.mul_nonsing_inv_cancel_left _ _ hu]
  · intro h
    ext ij
    change ((Ψ z)⁻¹ * derivativeAt Ψ z v) ij.1 ij.2 = _
    rw [h, Matrix.nonsing_inv_mul_cancel_left _ _ hu]

/-- Each rational polynomial relation of the central matrix
holds as a germ. Coordinates must be chosen compatibly with
the arithmetic structure for this hypothesis to be useful. -/
def RelationsPersist {I J : Type} (M : Vec d → Matrix I J ℂ) : Prop :=
  ∀ p : MvPolynomial (I × J) ℚ,
    MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun ij => M 0 ij.1 ij.2) p = 0 →
    ∀ᶠ z in 𝓝 (0 : Vec d),
      MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun ij => M z ij.1 ij.2) p = 0

theorem rationalCore_bracket_of_generic (h₀ : Ψ 0 = 1)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => Ψ t i j) 0)
    (hg : RelationsPersist (markingMatrix Ψ)) :
    ∀ A ∈ rationalCore (tangentMap Ψ).range, ∀ B ∈ rationalCore (tangentMap Ψ).range,
      A * B - B * A ∈ rationalCore (tangentMap Ψ).range := by
  apply rationalCore_bracket_of_lifts h₀ ha
  rintro A ⟨v, hv⟩ hi
  choose b hb using hi
  let c : Fin r × Fin r → ℚ := fun ij => b ij.1 ij.2
  have he : (fun ij => (c ij : ℂ)) = (fun ij => A ij.1 ij.2) := by
    funext ij
    simpa only [c, Rat.cast_intCast] using hb ij.1 ij.2
  have hd : (Ψ 0).det ≠ 0 := by simp [h₀]
  have hv' : (markingMatrix Ψ 0).mulVec v = (fun ij => (c ij : ℂ)) := by
    rw [he, markingMatrix_mulVec_iff hd, h₀, one_mul]
    exact hv
  obtain ⟨u, hu, hs⟩ := exists_analytic_solution_of_rational_relations
    (markingMatrix_analytic ha h₀) c hg ⟨v, hv'⟩
  refine ⟨u, hu.differentiableAt, ?_⟩
  filter_upwards [hs, (analytic_det_frame ha).continuousAt.eventually_ne hd] with z hz hdet i j
  rw [he, markingMatrix_mulVec_iff hdet] at hz
  exact congrArg (fun T => T i j) hz

end ZilberPink.Coordinates
