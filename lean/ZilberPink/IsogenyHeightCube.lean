import ZilberPink.IsogenyHeightCubeRank
import ZilberPink.IsogenyHeightEquivalence

/-!
# Testing only point drops of at least two on the third power

A matched pair gives a triple with at most one non-CM period
class by repeating the first parameter. This detects the full
polynomial determinant condition.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM
noncomputable section
open Factors AffineLine ModelObj HodgeSum

theorem determinantBound_of_cube
    (h : cubic.V.ArithmeticPointHeightBound {z | cubic.V.pointOrbitRank z + 2 ≤ cubic.V.data.a (whole cube.X)}) :
    DeterminantBound := by
  rw [cubic_eq] at h
  obtain ⟨t,ht⟩ := h
  obtain ⟨k,hk⟩ := reduced_triple
  let Q := block UpperCharts.form (block UpperCharts.form UpperCharts.form)
  obtain ⟨N,hN⟩ := reduced_smallMatches three.V.label Q k (7*t)
  refine ⟨N,fun {b} hb {x y} hx hy hX hY hn hm => ?_⟩
  let X := AffineLine.of x hx
  let Y := AffineLine.of y hy
  let z := triplePoint X Y
  obtain ⟨hz,hb'⟩ := cube_cost hb (x:=X) (y:=Y) hX hY
  have hd := triplePoint_rank (x:=X) (y:=Y) hm
  rw [cubic_eq] at hd
  have hh : three.V.intrinsicHeight (cube.M.pointsOf (fun _ => z) 0) ≤ b^(7*t) := by
    rw [pow_mul]
    exact (ht z hd hz).trans (Nat.pow_le_pow_left hb' _)
  exact hN hb (tripleValues_avoids X Y) (hk hb X Y hX hY) (length_at_point three.V z) hh
    (Sum.inl ()) (Sum.inr (Sum.inl ())) hn hm

theorem determinantBound_iff_cube_drop :
    DeterminantBound ↔
      cubic.V.ArithmeticPointHeightBound {z | cubic.V.pointOrbitRank z + 2 ≤ cubic.V.data.a (whole cube.X)} :=
  ⟨fun h => standard_power_height origin origin_stable 3 h _,determinantBound_of_cube⟩

theorem determinantBound_iff_powers :
    DeterminantBound ↔ ∀ k : ℕ, let V := (origin.joint line standard k).V
      V.ArithmeticPointHeightBound {z | V.pointOrbitRank z + 2 ≤ V.data.a (whole (origin.power line k).X)} :=
  ⟨fun h k => standard_power_height origin origin_stable k h _,fun h => determinantBound_of_cube (h 3)⟩

end
end ZilberPink.Legendre.IsogenyHeight
