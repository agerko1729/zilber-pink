import ZilberPink.SpinSliceTransfer
import ZilberPink.SpinFieldLowRank

/-! All special subvarieties of small-rank systems on arithmetic principal opens are arithmetic. -/

namespace ZilberPink.Coordinates.AffinePrincipal

open Set Function Filter Module
open scoped Topology
noncomputable section

variable {d n : ℕ} {p : PrimeChart.Pol d}

variable (hp : p ≠ 0) (ha : PrimeChart.ArithmeticProjection.Algebraic p)
  {r : ℕ} (V : Variation (obj p hp).M r)

include ha

theorem arithmetic_specials_low_rank (hr : r ≤ 3) : V.ArithmeticSpecials (B:=obj p hp) := by
  intro Y hY
  let B := obj p hp
  by_cases hy : Y = whole B.X
  · subst Y
    exact B.M.definedOverAlgebraics_univ
  have hd : sdim Y + 1 = d := by
    have hd' : sdim (whole B.X) = d := dimension p hp
    have hh : sdim (whole B.X) - sdim Y ≤ V.data.a (whole B.X) - V.data.a Y :=
      (V.data_bounds B.smooth).codim_le hY (le_whole Y)
    have hl : sdim Y < sdim (whole B.X) := sdim_strictMono B.smooth.1 (lt_of_le_of_ne (le_whole Y) hy)
    have hu := V.domain_le_one_low_rank hr (whole B.X)
    have h₀ : 0 ≤ V.data.a Y := Int.natCast_nonneg _
    omega
  refine arithmetic_special_divisor hp ha V (fun _ : Empty => V) (fun i => i.elim) ?_ hY hd
  intro P f hf hP _ u hu
  exact (AffineLine.singleton_defined_iff (AffineLine.stable_of_algebraic hP) u).mp
    (Fuchsian.SpinSquare.PointField.specials_low_rank (V:=V.pullback hf) hP hr _ hu)

end
end ZilberPink.Coordinates.AffinePrincipal
