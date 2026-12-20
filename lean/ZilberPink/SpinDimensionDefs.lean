import ZilberPink.SpinJointRay
import ZilberPink.AVEmbedding
import ZilberPink.ClosedFamilyPlane
import ZilberPink.PairLossRank

/-! Pointwise presentations by ternary Hodge structures in a single rational marking. -/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Coordinates Matrix Module Function Set WeightedVariation HodgeSum
noncomputable section

structure Frame where
  label : Fin 3 → ℤ
  Q : Square 3 ℚ
  H : Mat 3
  polarized : Polarized 0 label Q H
  shape : Shape label

abbrev Frame.rank (F : Frame) : ℤ := Joint.rank F.polarized

abbrev Frame.Matches (F D : Frame) : Prop := Joint.Match F.label F.Q F.H D.label D.Q D.H

variable {ι : Type} {r : ℕ}

structure Splits [Fintype ι] (F : ι → Frame) (P : ι → MTQuotient r 3) (a : Fin r → ℤ) (B : Mat r) : Prop where
  proj : ∀ i, WeightZeroMap (P i).q a B (F i).label (F i).H
  lift : ∀ i, WeightZeroMap (P i).sectionMap (F i).label (F i).H a B
  total : ∑ i, (P i).sectionMap * (P i).q = 1

abbrev base := ClosedFamily.plane ∅

abbrev system {a : Fin r → ℤ} {Q : Square r ℚ} {B : Mat r} (hB : Polarized 0 a Q B) :
    WeightedVariation base.M 0 := ⟨r,constantVariation base.M 0 a Q B hB,rfl⟩

abbrev Frame.system (F : Frame) := Dimension.system F.polarized

abbrev joint (F : ι → Frame) (L : List ι) : WeightedVariation base.M 0 :=
  sum (L.map fun i => (F i).system)

abbrev size (F : ι → Frame) (L : List ι) := (joint F L).V.pointOrbitRank Joint.mark

theorem Frame.bounds (F : Frame) : 0 ≤ F.rank ∧ F.rank ≤ 1 := by
  have h := F.system.V.domain_le_one_three (point Joint.mark)
  rw [F.system.V.domain_point] at h
  exact ⟨Filtered.rank_nonneg _ _,h⟩

end
end ZilberPink.Fuchsian.SpinSquare.Dimension
