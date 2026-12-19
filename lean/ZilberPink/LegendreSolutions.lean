import ZilberPink.LegendreScale

/-!
# Transformations of a fundamental pair of elliptic solutions
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace Patch

variable {z : ℂ}

theorem left_b (h : z.im ≠ 0) : left.b z = K z := by
  change (Complex.sqrt (1-z))⁻¹ * K (T z) = _
  rw [K_T h,inv_mul_cancel_left₀ (sqrt_ne (cut_nonreal h).1)]

theorem right_b (h : z.im ≠ 0) : right.b z = tau z * K z := by
  have hs : (S z).im ≠ 0 := S_im z ▸ neg_ne_zero.mpr h
  have ht : 1-S z = z := S_S z
  have he := sqrt_ne (show z ∈ Complex.slitPlane from Or.inr h)
  change Complex.I / Complex.sqrt z * K (T (S z)) = _
  rw [K_T hs,ht,tau,S]
  field_simp [K_ne (cut_nonreal h).1]

def act (g : G) (v : Fin 2 → ℂ) := ((g:ZMat).map (Int.castRingHom ℂ)).mulVec v

theorem act_one (v : Fin 2 → ℂ) : act 1 v = v := by simp [act]

theorem act_mul (g h : G) (v : Fin 2 → ℂ) : act (g*h) v = act g (act h v) := by
  rw [act,Matrix.SpecialLinearGroup.coe_mul,Matrix.map_mul,← Matrix.mulVec_mulVec]
  rfl

theorem sol_sheet (i : Patch) (h : z.im ≠ 0) : i.sol z = act (sheet (shift z) i) (middle.sol z) := by
  have hm : middle.b z = K z := one_mul _
  cases i
  · exact (act_one _).symm
  · have hv : left.value z = middle.value z + shift z := tau_T h
    ext k
    fin_cases k <;> simp [act,sheet,Matrix.mulVec,dotProduct,Fin.sum_univ_two,sol,hm,left_b h,hv]
    ring
  · have hs : (S z).im ≠ 0 := S_im z ▸ neg_ne_zero.mpr h
    have hv : right.value z = -1 / tau z - shift z := by
      change tau (T (S z)) = _
      rw [tau_T hs,tau_S (cut_nonreal h),shift_S h,Int.cast_neg,sub_eq_add_neg]
    have hj : middle.value z = tau z := rfl
    ext k
    fin_cases k <;> simp [act,sheet,Matrix.mulVec,dotProduct,Fin.sum_univ_two,sol,hm,right_b h,hv,hj]
    field_simp [tau_ne (cut_nonreal h)]
    ring

end Patch
end
end ZilberPink.Legendre
