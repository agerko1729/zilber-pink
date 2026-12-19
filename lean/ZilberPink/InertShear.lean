import ZilberPink.RamifiedPlane

/-!
# Changing the primitive fiber coordinate by a shear
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Plane

open Polynomial
noncomputable section
open scoped NumberField

variable {R S : Type} [CommRing R] [CommRing S]

def shear : Polynomial (Polynomial R) →+* Polynomial (Polynomial R) :=
  eval₂RingHom (eval₂RingHom (C.comp C) (C X + X)) X

theorem shear_fiber (F : Polynomial (Polynomial R)) (φ : R →+* S) (x : S) :
    fiber φ (shear F) x = (fiber φ F x).comp (X+C x) := by
  let e := eval₂RingHom (mapRingHom φ) (C x)
  have h : e.comp shear = (compRingHom (X+C x)).comp e := by
    ext <;> simp [e,shear]
  exact DFunLike.congr_fun h F

private theorem shear_zero_eval (F : Polynomial (Polynomial R)) : (shear F).eval 0 = F.eval 0 := by
  have h : (evalRingHom (0 : Polynomial R)).comp shear = evalRingHom 0 := by
    ext <;> simp [shear]
  exact DFunLike.congr_fun h F

theorem shear_zero (F : Polynomial (Polynomial R)) : (shear F).coeff 0 = F.coeff 0 := by
  rw [coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,shear_zero_eval]

private theorem shear_C (q : Polynomial R) : shear (C q) = (q.map C).comp (C X+X) := by
  change eval₂ _ _ (C q) = _
  rw [eval₂_C]
  change q.eval₂ _ _ = (q.map C).eval₂ C _
  rw [← eval_map,← eval_map,Polynomial.map_map]

theorem shear_one (F : Polynomial (Polynomial R)) :
    (shear F).coeff 1 = F.coeff 1 + (F.coeff 0).derivative := by
  let q := F.coeff 0
  let u := F.divX
  have he : shear F = X * shear u + (q.map C).comp (C X+X) := by
    conv_lhs => rw [← X_mul_divX_add F]
    rw [map_add,map_mul,show shear (X : Polynomial (Polynomial R)) = X by simp [shear],shear_C]
  have hi (p : Polynomial (Polynomial R)) : p.coeff 1 = p.derivative.eval 0 := by
    simp [← coeff_zero_eq_eval_zero,coeff_derivative]
  rw [hi,he,derivative_add,derivative_mul,derivative_comp,derivative_map]
  simp [shear_zero,← coeff_zero_eq_eval_zero,q,u,coeff_divX,eval_map]

end
end ZilberPink.Precision.LineApprox.LocalPacket.Plane
