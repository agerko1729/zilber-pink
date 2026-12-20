import ZilberPink.SchneiderCurve
import ZilberPink.RatioLogCell

/-!
# The elliptic function of an auxiliary integer grid
-/

namespace ZilberPink.Schneider

open Legendre.AtInfinity Legendre.CuspBalance Polynomial Filter
open scoped Topology
noncomputable section

open RatioLog
namespace Curve

def signal (D : Curve) (u : ℂ) {L : ℕ} (c : Grid L → ℤ) (β z : ℂ) :=
  ∑ i, (c i:ℂ) * ((D.line u 1 z)^i.1.val * (D.line u β z)^i.2.val)

theorem analytic_signal (D : Curve) {u : ℂ} (hu : u ∉ D.L.lattice) {L : ℕ} (c : Grid L → ℤ) (β : ℂ) :
    AnalyticAt ℂ (D.signal u c β) 0 := by
  have h (a : ℂ) : AnalyticAt ℂ (D.line u a) 0 := D.line_analytic (by simpa using hu)
  exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (((h 1).pow i.1.val).mul ((h β).pow i.2.val))

end Curve
end
end ZilberPink.Schneider
