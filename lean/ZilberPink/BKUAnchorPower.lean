import ZilberPink.BKUAnchorDiagonal

/-!
# The gain in orbit dimension on ordinary powers is independent of the exponent
-/

namespace ZilberPink.Coordinates.OwnEnvelope

open Function Set Filter
open scoped Topology
noncomputable section

open ModelObj WeightedVariation
variable {B : ModelObj} {w : ℤ}

variable (hb : B.M.StableOverAlgebraics) (W : WeightedVariation B.M w) (Y : Subvariety B.X)

/-- The diagonal and any projection give opposite inequalities for joint orbit gain. -/
theorem power_eq (n : ℕ) (hn : 0 < n) :
    (origin.joint B W n).V.envelopeGain (B:=origin.power B n)
      (origin.power_stable B origin_stable hb n) (PointExcess.power Y n) =
      W.V.envelopeGain hb Y := by
  let A := origin.power B n
  let ha : A.M.StableOverAlgebraics := origin.power_stable B origin_stable hb n
  let Z := PointExcess.power Y n
  let T := origin.joint B W n
  apply le_antisymm
  · apply T.V.envelopeGain_le_source (B:=A) (A:=B) ha hb (diagonal_regular B n)
      (diagonal_act hb n) (represents_diagonal W n)
    refine closure_minimal ?_ Z.isClosed
    rintro _ ⟨z,hz,rfl⟩
    exact (mem_power Y n _).mpr (fun j => (slot_diagonal n j z).symm ▸ hz)
  let i : Fin n := ⟨0,hn⟩
  let f := origin.slot_regular B n i
  have ht : pullback f W ∈ origin.slotList B W n :=
    List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  apply W.V.envelopeGain_le_source (A:=A) hb ha f
    (fun σ t => origin.slot_act B origin_stable hb n σ i t) (quotient_of_mem ht).representation
  refine closure_minimal ?_ Y.isClosed
  rintro _ ⟨t,hZ,rfl⟩
  exact (mem_power Y n t).mp hZ i

end
end ZilberPink.Coordinates.OwnEnvelope
