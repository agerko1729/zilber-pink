import Mathlib.Analysis.Calculus.Deriv.Prod
import ZilberPink.ACXInverse
import ZilberPink.EADerivative

/-!
# The adjoint differential system in a moving frame
-/

namespace ZilberPink.Fuchsian

open Set Filter Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open EndHodge Segre

variable {r : ℕ} {F : ℂ → Mat r} {T : Mat r} {z : ℂ}

theorem hasDerivAt_mat (h : ∀ i j, HasDerivAt (fun t => F t i j) (T i j) z) : HasDerivAt F T z := by
  let p : (Fin r × Fin r → ℂ) →ₗ[ℂ] Mat r :=
    { toFun := fun u i j => u (i,j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hh : HasDerivAt (fun t (s : Fin r × Fin r) => F t s.1 s.2) (fun s => T s.1 s.2) z :=
    hasDerivAt_pi.mpr fun s => h s.1 s.2
  exact (LinearMap.toContinuousLinearMap p).hasFDerivAt.comp_hasDerivAt z hh

theorem hasDerivAt_entry (h : HasDerivAt F T z) (i j : Fin r) : HasDerivAt (fun t => F t i j) (T i j) z :=
  (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).hasFDerivAt.comp_hasDerivAt z h

theorem adjoint_equation (h : HasDerivAt F (T * F z) z) (hd : (F z).det ≠ 0) :
    HasDerivAt (action ∘ F) (ad T * action (F z)) z := by
  have hi : HasDerivAt (fun t => (F t)⁻¹) (-((F z)⁻¹ * T)) z := by
    apply (inverse_derivative h hd).congr_deriv
    simp only [neg_mul,mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),mul_one]
  rw [ad,action,sub_mul,EndHodge.pair_mul,EndHodge.pair_mul,mul_one,one_mul]
  apply hasDerivAt_mat
  intro i j
  obtain ⟨a,b,rfl⟩ := exists_index i
  obtain ⟨c,d,rfl⟩ := exists_index j
  simp only [Function.comp_apply,action_index,Matrix.sub_apply,pair_index]
  simpa only [Matrix.neg_apply,mul_neg,sub_eq_add_neg] using
    (hasDerivAt_entry h a c).fun_mul (hasDerivAt_entry hi d b)

end
end ZilberPink.Fuchsian
