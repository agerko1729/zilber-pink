import ZilberPink.RTCircle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Flat extension on the fundamental groupoid

In chosen coordinates on the fibers, flat parallel transport
is an action of the fundamental groupoid. An intertwiner
of the based representations extends uniquely to all paths.
The extension preserves a real structure when both transports
and the initial intertwiner do. Equality of determinant
transports propagates the initial determinant.
-/

namespace ZilberPink.Arithmetic

/-- Parallel transport along homotopy classes of paths,
expressed in fiber coordinates. -/
structure ComplexTransport (X V : Type*) [TopologicalSpace X] [AddCommGroup V] [Module ℂ V] where
  along : ∀ {x y : X}, Path.Homotopic.Quotient x y → V ≃ₗ[ℂ] V
  refl : ∀ x, along (.refl x) = 1
  trans : ∀ {x y z : X} (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z),
    along (p.trans q) = along q * along p

namespace ComplexTransport

variable {X V : Type*} [TopologicalSpace X] [AddCommGroup V] [Module ℂ V]
    (P Q : ComplexTransport X V) (z : X)

theorem symm {x y : X} (p : Path.Homotopic.Quotient x y) : P.along p.symm = (P.along p)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← P.trans, Path.Homotopic.Quotient.trans_symm, P.refl]

noncomputable def monodromy : Representation ℂ (FundamentalGroup X z) V where
  toFun g := (P.along g.toPath).toLinearMap
  map_one' := congrArg LinearEquiv.toLinearMap (P.refl z)
  map_mul' g h := congrArg LinearEquiv.toLinearMap (P.trans h.toPath g.toPath)

/-- Naturality with respect to all path transports. -/
def Flat (F : X → V ≃ₗ[ℂ] V) : Prop :=
  ∀ {x y : X} (p : Path.Homotopic.Quotient x y), F y * P.along p = Q.along p * F x

variable [PathConnectedSpace X]

theorem existsUnique_flat (B : V ≃ₗ[ℂ] V)
    (h : ∀ g v, B (P.monodromy z g v) = Q.monodromy z g (B v)) :
    ∃! F : X → V ≃ₗ[ℂ] V, F z = B ∧ P.Flat Q F := by
  let p := fun x => Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath z x)
  let F := fun x => Q.along (p x) * B * (P.along (p x))⁻¹
  have he (γ : Path.Homotopic.Quotient z z) : B * P.along γ = Q.along γ * B :=
    LinearEquiv.ext (h (.fromPath γ))
  have hz : F z = B := by
    dsimp only [F]
    rw [← he, mul_inv_cancel_right]
  refine ⟨F, ⟨hz, fun {x y} γ => ?_⟩, ?_⟩
  · have ht := he ((p x).trans (γ.trans (p y).symm))
    simp only [trans, symm] at ht
    have hh := congrArg (fun u => Q.along (p y) * u * (P.along (p x))⁻¹) ht
    simpa only [F, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using hh
  rintro G ⟨hg, hh⟩
  funext x
  simpa only [F, hg, mul_inv_cancel_right] using congrArg (· * (P.along (p x))⁻¹) (hh (p x))

variable {P Q} {F : X → V ≃ₗ[ℂ] V}

theorem Flat.det_eq (h : P.Flat Q F)
    (hd : ∀ {x y} (p : Path.Homotopic.Quotient x y), (P.along p).det = (Q.along p).det) (x : X) :
    (F x).det = (F z).det := by
  let p := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath z x)
  have he := congrArg LinearEquiv.det (h p)
  rw [map_mul, map_mul, hd, mul_comm ((Q.along p).det)] at he
  exact mul_right_cancel he

/-- Specialize `j` to complex conjugation in real coordinates. -/
theorem Flat.commutes (h : P.Flat Q F) (j : X → V → V)
    (hp : ∀ {x y} (p : Path.Homotopic.Quotient x y) v, P.along p (j x v) = j y (P.along p v))
    (hq : ∀ {x y} (p : Path.Homotopic.Quotient x y) v, Q.along p (j x v) = j y (Q.along p v))
    (hz : ∀ v, F z (j z v) = j z (F z v)) (x : X) (v : V) : F x (j x v) = j x (F x v) := by
  let p := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath z x)
  have he (w : V) : F x (P.along p w) = Q.along p (F z w) := DFunLike.congr_fun (h p) w
  obtain ⟨w, rfl⟩ := (P.along p).surjective v
  rw [← hp, he, he, hz, hq]

end ComplexTransport
end ZilberPink.Arithmetic
