import ZilberPink.MHConjugation
import ZilberPink.ARRegularHom

/-!
# Finite image of a regular representation with zero differential

The derivative vanishes along every one-parameter subgroup
by translation. The exponentials then lie in the kernel.
Disconnected source groups are allowed.
-/

namespace ZilberPink.Coordinates.RegularHom

open NormedSpace
open scoped Matrix.Norms.Elementwise

variable {r s : ℕ} {G : Set (Mat r)} {F : Mat r → Mat s}
    (h : RegularHom G F) (hG : RationalGroup G)
include h hG

theorem exp_eq_one_of_deriv_eq_zero {X : Mat r} (hX : X ∈ lie G) (hz : fderiv ℂ F 1 X = 0) :
    F (exp X) = 1 := by
  let f := F ∘ expFlow X
  have hx : HasDerivAt (expFlow X) X 0 := by
    change HasDerivAt (fun t i j => expFlow X t i j) (fun i j => X i j) 0
    exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => expFlow_deriv X i j
  have hd : HasDerivAt f 0 0 := by
    have hg := ((h.analyticAt (A := 1) (by simp)).differentiableAt.hasFDerivAt.restrictScalars ℝ)
    have he := hg.comp_hasDerivAt_of_eq 0 hx (expFlow_zero X).symm
    change HasDerivAt f (fderiv ℂ F 1 X) 0 at he
    rwa [hz] at he
  have he (t : ℝ) : HasDerivAt f 0 t := by
    let L := (LinearMap.mulLeft ℝ (f t)).toContinuousLinearMap
    have hh : HasDerivAt (fun u : ℝ => f (u - t)) 0 t := by
      let g := fun u : ℝ => u - t
      have hd' : HasDerivAt f 0 (g t) := by rwa [show g t = 0 from sub_self t]
      have ht : HasDerivAt g 1 t := (hasDerivAt_id t).sub_const t
      change HasDerivAt (f ∘ g) 0 t
      simpa only [one_smul] using hd'.scomp t ht
    have hp := L.hasFDerivAt.comp_hasDerivAt t hh
    rw [map_zero] at hp
    apply hp.congr_of_eventuallyEq
    refine Filter.Eventually.of_forall fun u => ?_
    change F (expFlow X u) = F (expFlow X t) * F (expFlow X (u - t))
    rw [← h.mul _ (hG.expFlow_mem hX t) _ (hG.expFlow_mem hX _), ← expFlow_add, add_sub_cancel]
  have hf := is_const_of_deriv_eq_zero (fun t => (he t).differentiableAt) (fun t => (he t).deriv) 1 0
  simpa only [f, Function.comp_apply, expFlow, one_smul, zero_smul, exp_zero, h.one] using hf

theorem finite_image_of_deriv_eq_zero (hz : ∀ X ∈ lie G, fderiv ℂ F 1 X = 0) : (F '' G).Finite := by
  apply hG.finite_image_of_exp
  intro A hA X hX
  rw [h.mul A hA _ (hG.exp_mem hX), h.exp_eq_one_of_deriv_eq_zero hG hX (hz X hX), mul_one]

end ZilberPink.Coordinates.RegularHom
