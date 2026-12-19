import ZilberPink.LegendreReciprocalParameter
import ZilberPink.LegendreDeltaInvariant

/-!
# A reciprocal relation between the shifted j-invariants
-/

namespace ZilberPink.Legendre.Reciprocal

noncomputable section

theorem j_sub (x : ℂ) (h₀ : x ≠ 0) (h₁ : x ≠ 1) :
    jInvariant x - 1728 = 64*(x+1)^2*(x-2)^2*(2*x-1)^2 / (x^2*(1-x)^2) := by
  unfold jInvariant
  field_simp [sub_ne_zero.mpr h₁.symm]
  ring

theorem j_product {x : ℂ} (hx : x ∉ poles) :
    (jInvariant x - 1728) * (jInvariant (F x) - 1728) = 1728^2 := by
  obtain ⟨h₀,h₁,_,hh,h₂⟩ := avoids hx
  have hy := avoids (F_mem hx)
  have hp := denom_F hx
  have hq : 2*x-1 ≠ 0 := by
    intro he
    apply hh
    linear_combination he/2
  have hu : F x+1 = 3*x/(x+1) := by unfold F; field_simp; ring
  have hv : F x-2 = -3/(x+1) := by unfold F; field_simp; ring
  have hw : 2*F x-1 = 3*(x-1)/(x+1) := by unfold F; field_simp; ring
  have hz : 1-F x = (2-x)/(x+1) := by unfold F; field_simp; ring
  rw [j_sub x h₀ h₁,j_sub (F x) hy.1 hy.2.1,hu,hv,hw,hz,F]
  have hh' : x*2-1 ≠ 0 := by rwa [mul_comm]
  field_simp [sub_ne_zero.mpr h₁.symm,sub_ne_zero.mpr h₂.symm]
  ring

end
end ZilberPink.Legendre.Reciprocal
