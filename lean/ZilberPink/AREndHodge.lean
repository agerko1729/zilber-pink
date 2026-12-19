import ZilberPink.ARSurjective
import ZilberPink.ENAction

/-!
# Point group and Lie space of the endomorphism Hodge structure

Conjugation is a regular rational representation. It carries
the Hodge torus to that on the weight-zero endomorphism space.
-/

namespace ZilberPink.Coordinates.EndHodge

open scoped Matrix.Norms.Elementwise

variable {r : ℕ} {G : Set (Mat r)}

theorem regularHom (hG : RationalGroup G) : RegularHom G action where
  regular u v := by
    obtain ⟨i, j, rfl⟩ := exists_index u
    obtain ⟨k, l, rfl⟩ := exists_index v
    simp only [action_index]
    exact (FrameRegular.entry i k).mul (FrameRegular.inv_entry l j)
  one := action_one
  mul A _ B _ := action_mul A B
  map σ _ hA := action_map σ (hG.det_ne hA)

theorem image_pointGroup (w : ℤ) (a : Fin r → ℤ) {B : Mat r} (hB : B.det ≠ 0) :
    action '' pointGroup w a B = pointGroup 0 (label a) (action B) :=
  (regularHom (rational_pointGroup w a B hB)).image_pointGroup hB (action_det_ne hB)
    (fun _ hz => action_torusOperator w a hB hz)

theorem map_lieSpace (w : ℤ) (a : Fin r → ℤ) {B : Mat r} (hB : B.det ≠ 0) :
    (lieSpace (rational_pointGroup w a B hB)).map (fderiv ℂ action 1).toLinearMap =
      lieSpace (rational_pointGroup 0 (label a) (action B) (action_det_ne hB)) :=
  (regularHom (rational_pointGroup w a B hB)).map_lieSpace hB (action_det_ne hB)
    (fun _ hz => action_torusOperator w a hB hz)

end ZilberPink.Coordinates.EndHodge
