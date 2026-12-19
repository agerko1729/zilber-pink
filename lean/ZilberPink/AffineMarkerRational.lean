import ZilberPink.AffineMarkers
import ZilberPink.AffineRationalMultiple

/-!
# The extra Legendre parameters preserve rationality of the affine open
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal

open PrimeChart MvPolynomial
variable {d : ℕ} (p : Pol d)

namespace Markers

open Legendre

theorem dvd_cut : p ∣ cut p := by
  by_cases h : p = 1
  · rw [h]
    exact one_dvd _
  have hd : p ∣ marker p none * (marker p none - 1) := by
    simp only [marker,if_neg h]
    exact dvd_mul_right _ _
  exact hd.trans (Finset.dvd_prod_of_mem (fun a : Index d => marker p a * (marker p a - 1)) (Finset.mem_univ none))

variable (q : RationalPolynomial d)

def rationalMarker : Index d → RationalPolynomial d
  | none => if rationalMap d q = 1 then 2 else q
  | some a => X a.1 + C (a.2.val : ℚ)

theorem map_marker (a : Index d) : rationalMap d (rationalMarker q a) = marker (rationalMap d q) a := by
  cases a with
  | none =>
    by_cases h : rationalMap d q = 1
    · simp only [rationalMarker,marker,if_pos h,map_ofNat]
    · simp only [rationalMarker,marker,if_neg h]
  | some a => simp [rationalMarker,marker,rationalMap]

def rationalCut : RationalPolynomial d := ∏ a, rationalMarker q a * (rationalMarker q a - 1)

theorem map_cut : rationalMap d (rationalCut q) = cut (rationalMap d q) := by
  simp only [rationalCut,cut,map_prod,map_mul,map_sub,map_one,map_marker]

theorem rationalCut_ne (hq : q ≠ 0) : rationalCut q ≠ 0 := fun h =>
  cut_ne _ (rationalMap_ne hq) (by rw [← map_cut,h,map_zero])

end Markers

end AffinePrincipal
end
end ZilberPink.Coordinates
