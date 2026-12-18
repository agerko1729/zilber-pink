import ZilberPink.WeierstrassDivision
import ZilberPink.WeierstrassImplicit

/-!
# Weierstrass preparation for holomorphic germs
-/

namespace ZilberPink.Coordinates.Weierstrass

open Filter
open scoped Topology

/-- A holomorphic germ of finite order in its last variable factors
as a monic polynomial of that degree times an analytic unit. All
lower coefficients are analytic and vanish at the central parameter. -/
theorem preparation {d m : ℕ} {f : Vec d × ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (ho : analyticOrderAt (fun z : ℂ => f (0, z)) 0 = (m : ℕ∞)) :
    ∃ (c : Vec d → Vec m) (g : Vec d × ℂ → ℂ), AnalyticAt ℂ c 0 ∧ c 0 = 0 ∧
      AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧ ∀ᶠ p in 𝓝 0, f p = monic (c p.1) p.2 * g p := by
  obtain ⟨R, U, hR, hU, he⟩ := division (m := m) hf
  exact preparation_of_division hf ho hR hU he

end ZilberPink.Coordinates.Weierstrass
