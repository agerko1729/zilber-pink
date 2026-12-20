import ZilberPink.LegendreAtlas

/-!
# Legendre parameters with two rational square roots
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace NeatMarker

def lam (x : ℂ) := 4 * x^2 / (1 + x^2)^2

theorem denominator_ne {x : ℂ} (h : lam x ≠ 0) : 1 + x^2 ≠ 0 := by
  intro he
  simp [lam,he] at h

theorem square (x : ℂ) : (2*x / (1+x^2))^2 = lam x := by
  unfold lam
  rw [div_pow]
  ring

theorem square_complement {x : ℂ} (h : lam x ≠ 0) : ((1-x^2) / (1+x^2))^2 = 1 - lam x := by
  have hn := denominator_ne h
  unfold lam
  field_simp
  ring

end NeatMarker
end
end ZilberPink.Legendre
