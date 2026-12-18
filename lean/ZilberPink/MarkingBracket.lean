import Mathlib.Analysis.Calculus.VectorField
import ZilberPink.GraphDifferential

/-!
# Constant Lie directions of a moving marking (§8.1)

The derivative in a lifting field has the form ΨA with A
constant. The bracket of two such fields maps to the
commutator at a point where Ψ is the identity. We only
assume the lift identity locally, in coordinates.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {r d : ℕ} {Ψ : Vec d → Mat r} {A B : Mat r} {V W : Vec d → Vec d}

/-- A local vector field lifting a constant Maurer–Cartan value. -/
structure LiftsMatrix (Ψ : Vec d → Mat r) (V : Vec d → Vec d) (A : Mat r) : Prop where
  differentiable : DifferentiableAt ℂ V 0
  lift : ∀ᶠ x in 𝓝 0, ∀ i j, fderiv ℂ (fun y => Ψ y i j) x (V x) = (Ψ x * A) i j

theorem LiftsMatrix.at_center (h : LiftsMatrix Ψ V A) (h₀ : Ψ 0 = 1) :
    tangent Ψ (V 0) = A := by
  ext i j
  simpa only [tangent, h₀, one_mul] using h.lift.self_of_nhds i j

private theorem derivative_of_lift (h : LiftsMatrix Ψ V A)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => Ψ t i j) 0) (v : Vec d) (i j : Fin r) :
    fderiv ℂ (fun x => fderiv ℂ (fun y => Ψ y i j) x (V x)) 0 v =
      (tangent Ψ v * A) i j := by
  have he : (fun x => fderiv ℂ (fun y => Ψ y i j) x (V x)) =ᶠ[𝓝 0]
      (fun x => (Ψ x * A) i j) := h.lift.mono (fun _ hx => hx i j)
  rw [he.fderiv_eq]
  have hc : tangent (fun _ : Vec d => A) v = 0 := by ext; simp [tangent]
  have ht := tangent_mul_frame (B := fun _ => A) ha (fun _ _ => analyticAt_const) v
  rw [hc, mul_zero, zero_add] at ht
  exact congrArg (fun X => X i j) ht

/-- The sign agrees with Ω = Ψ⁻¹ dΨ. -/
theorem tangent_bracket_of_lifts (h₀ : Ψ 0 = 1)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => Ψ t i j) 0)
    (hv : LiftsMatrix Ψ V A) (hw : LiftsMatrix Ψ W B) :
    tangent Ψ (VectorField.lieBracket ℂ V W 0) = A * B - B * A := by
  ext i j
  have hf : ContDiffAt ℂ 2 (fun t => Ψ t i j) 0 := (ha i j).contDiffAt
  change fderiv ℂ (fun t => Ψ t i j) 0 (VectorField.lieBracket ℂ V W 0) = _
  rw [VectorField.fderiv_apply_lieBracket hf (by simp) hw.differentiable hv.differentiable,
    derivative_of_lift hw ha, derivative_of_lift hv ha, hv.at_center h₀, hw.at_center h₀]
  rfl

end ZilberPink.Coordinates
