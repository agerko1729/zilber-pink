import ZilberPink.RTExtension
import ZilberPink.RTHodge

/-!
# Extending the Hodge rotation from a normal fiber group

The input consists of genuine path transports on the
fundamental groupoid. Rotation is assumed to preserve
the determinant transport and reality. Continuity on
individual paths gives continuity of the resulting
isomorphisms in the circle parameter.
-/

namespace ZilberPink.Coordinates.HodgeRotation

open Arithmetic

variable {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] {r : ℕ}

private theorem continuous_action {f : Circle → Vec r ≃ₗ[ℂ] Vec r} {v : Circle → Vec r}
    (hf : ∀ x, Continuous (fun t => f t x)) (hv : Continuous v) : Continuous (fun t => f t (v t)) := by
  let A := fun t => LinearMap.toMatrix' (f t).toLinearMap
  have ha : Continuous A := by
    apply continuous_pi fun i => continuous_pi fun j => ?_
    simp only [A, LinearMap.toMatrix'_apply]
    exact (continuous_apply i).comp (hf _)
  have he (t) : (A t).mulVec (v t) = f t (v t) := LinearMap.toMatrix'_mulVec _ _
  simpa only [he] using ha.matrix_mulVec hv

variable (P : ComplexTransport X (Vec r)) (Q : Circle → ComplexTransport X (Vec r)) (z : X)
    (N : Subgroup (FundamentalGroup X z)) [N.Normal]
    [Representation.IsIrreducible ((P.monodromy z).comp N.subtype)]
    {a : Fin r → ℤ} {H : Mat r} (hH : H.det ≠ 0)

/-- A circle of flat twists intertwined on the irreducible normal
subgroup by the Hodge rotation admits a unique family of real,
determinant-one flat identifications extending that rotation. -/
theorem existsUnique_flat_rotation
    (hreal : ∀ p v, v ∈ piece a H p → star v ∈ piece a H (0 - p))
    (hN : ∀ t u, u ∈ N → ∀ v, action a hH t (P.monodromy z u v) =
      (Q t).monodromy z u (action a hH t v))
    (h₀ : Q 1 = P)
    (hd : ∀ t {x y} (p : Path.Homotopic.Quotient x y), ((Q t).along p).det = (P.along p).det)
    (hc : ∀ {x y} (p : Path.Homotopic.Quotient x y) v, Continuous (fun t => (Q t).along p v))
    (hr : ∀ t {x y} (p : Path.Homotopic.Quotient x y) v, (Q t).along p (star v) = star ((Q t).along p v)) :
    ∃! F : Circle → X → Vec r ≃ₗ[ℂ] Vec r,
      (∀ t, F t z = action a hH t ∧ P.Flat (Q t) (F t) ∧ (∀ x, (F t x).det = 1) ∧
        ∀ x v, F t x (star v) = star (F t x v)) ∧
      (∀ x, F 1 x = 1) ∧ ∀ x v, Continuous (fun t => F t x v) := by
  let B := action a hH
  have hb (v : Vec r) : Continuous (fun t => B t v) :=
    (continuous_matrix a H).matrix_mulVec continuous_const
  have ht (g : FundamentalGroup X z) (v : Vec r) :
      Continuous (fun t => twistRatio (P.monodromy z) ((Q t).monodromy z) (B t) g v) := by
    change Continuous (fun t => (matrix a H t⁻¹).mulVec ((Q t).along g.toPath (B t (P.monodromy z g⁻¹ v))))
    exact ((continuous_matrix a H).comp continuous_inv).matrix_mulVec (continuous_action (hc g.toPath) (hb _))
  have he (t : Circle) := P.existsUnique_real_flat_of_circle_twist Q z N B (fun _ => star)
    hN hd ht h₀ (action_one a hH) hr (action_star hH hreal) (action_det hH hreal) t
  choose F hF hu using he
  refine ⟨F, ⟨hF, ?_, ?_⟩, fun G hG => funext fun t => hu t _ (hG.1 t)⟩
  · intro x
    let p := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath z x)
    have h := (hF 1).2.1 p
    have hh : F 1 z = 1 := (hF 1).1.trans (action_one a hH)
    rw [hh, mul_one, h₀] at h
    exact mul_eq_right.mp h
  intro x v
  let p := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath z x)
  obtain ⟨u, rfl⟩ := (P.along p).surjective v
  have hh (t : Circle) : F t x (P.along p u) = (Q t).along p (B t u) := by
    rw [← (hF t).1]
    exact DFunLike.congr_fun ((hF t).2.1 p) u
  simp only [hh]
  exact continuous_action (hc p) (hb u)

end ZilberPink.Coordinates.HodgeRotation
