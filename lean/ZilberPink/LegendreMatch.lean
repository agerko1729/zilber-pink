import ZilberPink.LegendreLine

/-!
# Local projective relations between elliptic periods
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

def Matches (T : Mat 2) (x y : ℂ) : Prop :=
  T 0 0 * x + T 0 1 = y * (T 1 0 * x + T 1 1)

def Corresponds (x : ℂ) (y : ℂ → ℂ) : Prop :=
  ∃ T : Mat 2, T.det ≠ 0 ∧
    ∀ᶠ t in 𝓝 0, Matches T ((Patch.pick x).value (x+t)) ((Patch.pick (y 0)).value (y t))

end
end ZilberPink.Legendre
