import ZilberPink.RecordPolynomial
import ZilberPink.MaximalPointDrops
import ZilberPink.MTListSingle

/-!
# An auxiliary variation with a prescribed orbit drop on a line
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal.Incidence

open PrimeChart MvPolynomial
variable {d n : ℕ}

abbrev openObj (q : RatPol d) (hq : q ≠ 0) := obj (rationalMap d q) (rationalMap_ne hq)

/-- One scalar value has a large orbit drop on a rational open of the line. -/
structure Amplifier (w : ℂ) (k : ℕ) where
  q : RatPol 1
  hq : q ≠ 0
  hw : (fun _ => w) ∈ region (rationalMap 1 q)
  W : WeightedVariation (openObj q hq).M 1
  drop : (k : ℤ) ≤ W.V.data.a (whole (openObj q hq).X) -
    W.V.pointOrbitRank (into (rationalMap 1 q) ⟨_,hw⟩)

namespace Amplifier

variable {w : ℂ} {k : ℕ} (A : Amplifier w k)

abbrev B := openObj A.q A.hq
def center : A.B.X := into (rationalMap 1 A.q) ⟨_,A.hw⟩

theorem whole_of_two (Y : Subvariety A.B.X) {x y : A.B.X}
    (hx : x ∈ (Y : Set A.B.X)) (hy : y ∈ (Y : Set A.B.X)) (hne : x ≠ y) : Y = whole A.B.X := by
  have hle : point x ≤ Y := singleton_subset_iff.mpr hx
  have hp : point x < Y := lt_of_le_of_ne hle (fun he => hne (show y = x from he.ge hy).symm)
  by_contra hn
  have hj := sdim_strictMono A.B.smooth.1 hp
  have hY := sdim_strictMono A.B.smooth.1 (lt_of_le_of_ne (le_whole Y) hn)
  rw [A.B.point_dim] at hj
  have hd : sdim (whole A.B.X) = 1 := dimension _ _
  omega

end Amplifier

end AffinePrincipal.Incidence
end
end ZilberPink.Coordinates
