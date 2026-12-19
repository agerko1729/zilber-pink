import ZilberPink.YRShear
import ZilberPink.MOMatrixGroup
import ZilberPink.MLSpan

/-!
# Conjugate flag tests on the polynomial closure of a group

The conjugator must be invertible. The operator and
the flag step can have arbitrary complex coordinates.
-/

namespace ZilberPink.Coordinates.MatrixWords

open Set

variable {r : ℕ} {S : Set (Mat r)} (hS : ∀ A ∈ S, A.det ≠ 0)

include hS

theorem conjugate_mem_affine (D : Mat r) {A : Mat r} (ha : A ∈ frameClosure S) :
    A * D * A⁻¹ ∈ affine ((fun T => T * D * T⁻¹) '' S) := by
  have he (i j : Fin r) : FrameRegular (fun T : Mat r => (T * D * T⁻¹) i j) :=
    FrameRegular.sum Finset.univ fun k => (FrameRegular.sum Finset.univ fun l =>
      (FrameRegular.entry i l).mul (FrameRegular.const (D l k))).mul (FrameRegular.inv_entry k j)
  intro p hp
  exact (FrameRegular.eval_polynomial (fun ij : Fin r × Fin r => he ij.1 ij.2) p).zero_of_mem_closure hS
    (fun T hT => hp _ ⟨T,hT,rfl⟩) ha

theorem conjugate_mapsTo_of_frameClosure {F : Submodule ℂ (Vec r)} {D : Mat r}
    (h : ∀ T ∈ S, MapsTo (T * D * T⁻¹).mulVec F F) {A : Mat r} (ha : A ∈ frameClosure S) :
    MapsTo (A * D * A⁻¹).mulVec F F := by
  refine mapsTo_of_mem_affine ?_ (conjugate_mem_affine hS D ha)
  rintro _ ⟨T,hT,rfl⟩
  exact h T hT

end ZilberPink.Coordinates.MatrixWords

namespace ZilberPink.PairedFlags

open Coordinates MatrixWords Set

variable {r : ℕ} {Z : Type*} [AddCommGroup Z] [Module ℂ Z] {S : Set (Mat r)} (π : Vec r →ₗ[ℂ] Z)

def HasShears (S : Set (Mat r)) : Prop :=
  ∀ u : Z →ₗ[ℂ] Vec r, u.range ≤ π.ker → LinearMap.toMatrix' (shear π u) ∈ frameClosure S

theorem preservesShears_of_frameClosure (hS : ∀ A ∈ S, A.det ≠ 0) (hu : HasShears π S)
    {F : Submodule ℂ (Vec r)} {D : Module.End ℂ (Vec r)}
    (h : ∀ T ∈ S, MapsTo (T * LinearMap.toMatrix' D * T⁻¹).mulVec F F) :
    PreservesShears π F D := by
  intro u hU x hx
  let e : Module.End ℂ (Vec r) ≃ₐ[ℂ] Mat r := Matrix.toLinAlgEquiv'.symm
  have he : e (shear π u) * e (shear π (-u)) = 1 := by
    rw [← map_mul, shear_inv π u hU, map_one]
  have ha := conjugate_mapsTo_of_frameClosure hS h (hu u hU) hx
  change (e (shear π u) * e D * (e (shear π u))⁻¹).mulVec x ∈ F at ha
  rw [Matrix.inv_eq_right_inv he, ← map_mul, ← map_mul] at ha
  change (LinearMap.toMatrix' (shear π u * D * shear π (-u))).mulVec x ∈ F at ha
  rwa [LinearMap.toMatrix'_mulVec] at ha

end ZilberPink.PairedFlags
