import ZilberPink.CMPoleGap
import ZilberPink.CMFundamentalBound

/-!
# Separation of the principal absolute value from smaller discriminants
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace Delta

open CM

open UpperHalfPlane ModularGroup
variable (v : ℂ)

/-- A relative gap of order at least $1/m$ separates the principal
value from every different one of index at most $m$. -/
theorem principal_norm_gap :
    ∀ᶠ m : ℕ in atTop, ∀ n ≤ m, ∀ z ∈ Points n, J z ≠ J (CM.principal m) →
      ‖J (CM.principal m) + v‖ ≤ 6*(m : ℝ)*(‖J (CM.principal m) + v‖ - ‖J z + v‖) := by
  obtain ⟨C,hC,hu,he⟩ := estimate_domain v
  filter_upwards [he,principal_large v (14*C) 1,eventually_ge_atTop 2] with m he hL hm
  intro n hn z hz hne
  let t : ℍ := ⟨z,points_upper hz⟩
  obtain ⟨g,hg⟩ := exists_smul_mem_fd t
  let u := g • t
  have hv : J u = J z := modular_J.action g t
  have hp : (u : ℂ) ∈ Points n := by
    rw [show (u : ℂ) = frac g z from (frac_smul g t).symm]
    exact points_frac hz g
  have hd := modular_J.height_gap hp hn hm (by rwa [hv])
  have hM : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (by omega)
  have hgap := exp_gap hM (mul_nonneg (by norm_num) u.im_pos.le) hd
  have hr := hu u hg
  rw [hv,show 2*Real.pi*u.im = Real.pi*(2*u.im) by ring] at hr
  let X := ‖J (CM.principal m)+v‖
  let Y := ‖J z + v‖
  let E := Real.exp (Real.pi*Real.sqrt m)
  let F := Real.exp (Real.pi*(2*u.im))
  change |X-E| ≤ C at he
  change Y ≤ F+C at hr
  change E ≤ 3*(m : ℝ)*(E-F) at hgap
  rw [pow_one] at hL
  change 14*C*(m : ℝ) < X at hL
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  have h' := mul_le_mul_of_nonneg_left (show E-F ≤ X-Y+2*C by linarith only [h₁,hr])
    (show (0:ℝ) ≤ 3*m by positivity)
  change X ≤ 6*(m:ℝ)*(X-Y)
  nlinarith only [hgap,h',h₂,hL,mul_le_mul_of_nonneg_right hM hC]

end Delta
end
end ZilberPink.Legendre
