import ZilberPink.LegendreSheafExample
import ZilberPink.AnalyticZilberPink

/-!
# The elliptic example with analytic function sheaves
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

namespace Dilation

open AffineLine
variable {c : ℂ}

theorem analytic_finite (h : c ∉ bad) (z : (curveModel c).X) (Γ : Subgroup (RationalChange 4))
    (hg : (integral (nonzero h)).atlas.monodromyGroup z ≤ Γ)
    (hl : (integral (nonzero h)).atlas.ArithmeticLevel (smooth _) z Γ) :
    center (nonzero h) ∈ locus ((integral (nonzero h)).atlas.atypicalBySheaf (smooth _) hg hl.domain) ∧
      FiniteUnion ((integral (nonzero h)).atlas.atypicalBySheaf (smooth _) hg hl.domain) := by
  rw [Variation.atypicalBySheaf_eq]
  exact integral_finite h z Γ hg hl

end Dilation
end
end ZilberPink.Legendre
