import ZilberPink.LegendreTranscendental
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber

/-!
# Explicit rank-four integral examples with a nonempty numerical atypical locus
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

/-- Mathlib's series starts at index zero. -/
def slope (m : ℕ) : ℂ := liouvilleNumber (m:ℝ)

theorem transcendental_slope {m : ℕ} (hm : 2 ≤ m) : Transcendental ℚ (slope m) := by
  intro h
  apply transcendental_liouvilleNumber hm
  have he : IsAlgebraic ℚ (algebraMap ℝ ℂ (liouvilleNumber (m:ℝ))) := h
  exact (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr
    ((isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).mp he)

theorem slope_ne_zero {m : ℕ} (hm : 2 ≤ m) : slope m ≠ 0 := nonzero (good_of_transcendental (transcendental_slope hm))

def liouville {m : ℕ} (hm : 2 ≤ m) : StalkVariation (curveModel (slope m)).M 4 :=
  integral (slope_ne_zero hm)

/-- For each m ≥ 2 the numerical locus consists of the center.
At every arithmetic level the combined locus contains this point
and is the union of finitely many atypical special subvarieties. -/
theorem liouville_zilberPink {m : ℕ} (hm : 2 ≤ m) :
    let D := liouville hm
    let w := center (slope_ne_zero hm)
    let B := curveModel (slope m)
    D.weight = 1 ∧ sdim (whole B.X) = 1 ∧ D.atlas.data.p (whole B.X) = 1 ∧
      D.atlas.data.a (whole B.X) = 2 ∧ locus D.atlas.data.numerical = {w} ∧
      (∀ z, ∃ Γ, D.atlas.monodromyGroup z ≤ Γ ∧ D.atlas.ArithmeticLevel B.smooth z Γ) ∧
      ∀ z Γ (hg : D.atlas.monodromyGroup z ≤ Γ) (hl : D.atlas.ArithmeticLevel B.smooth z Γ),
        w ∈ locus (D.atlas.atypicalBySheaf B.smooth hg hl.domain) ∧
          FiniteUnion (D.atlas.atypicalBySheaf B.smooth hg hl.domain) := by
  have h := good_of_transcendental (transcendental_slope hm)
  obtain ⟨hp,ha,hn⟩ := integral_ranks h
  exact ⟨rfl,sdim_whole _,hp,ha,hn,(liouville hm).atlas.exists_arithmeticLevel (smooth _),analytic_finite h⟩

end Dilation
end
end ZilberPink.Legendre
