import ZilberPink.IsogenyHeightRecovery
import ZilberPink.IsogenyHeightPowers
import ZilberPink.IsogenyHeightPairCost
import ZilberPink.CorrespondencePointCurves

/-!
# Equivalence between the isogeny and elliptic height conditions

The determinant condition is equivalent even to the intrinsic
height test restricted to arithmetic rank drops on a single
Legendre square. The direct implication covers arbitrary powers.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM
noncomputable section
open Factors AffineLine PeriodSquare Tensor

theorem length_at_point {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (x : X) :
    LengthBound V.weight V.label (V.Q x) (V.H x x) (V.intrinsicHeight (M.pointsOf (fun _ => x) 0)) := by
  obtain ⟨y,hy,_,hh⟩ := V.intrinsicHeight_spec (M.pointsOf (fun _ => x) 0)
  rwa [show y = x from hy] at hh

theorem reduced_square : ∃ k : ℕ, ∀ {b : ℕ}, 2 ≤ b → ∀ x : Plane,
    Cost (coord x.fst) b → Cost (coord x.snd) b →
      Reduced PeriodSquare.pair.label (PeriodSquare.pair.Q x) (PeriodSquare.pair.H x x) (coords x) (b^k) := by
  obtain ⟨k,h⟩ := reduced_single
  refine ⟨k,fun {b} hb x hx hy => ?_⟩
  have he := (h hb (coord_notMem x.fst) hx).plus (h hb (coord_notMem x.snd) hy)
  let f : Fin 2 → Unit ⊕ Unit := ![Sum.inl (),Sum.inr ()]
  exact he.reindex f (by rintro (i|i); exact ⟨0,rfl⟩; exact ⟨1,rfl⟩) (by intro i; fin_cases i <;> rfl)

theorem determinantBound_of_square
    (h : PeriodSquare.pair.ArithmeticPointHeightBound {z | PeriodSquare.pair.pointOrbitRank z ≤ 1}) :
    DeterminantBound := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨k,hk⟩ := reduced_square
  let V := PeriodSquare.pair
  let Q := HodgeSum.block UpperCharts.form UpperCharts.form
  obtain ⟨N,hN⟩ := reduced_smallMatches V.label Q k (4*t)
  refine ⟨N,fun {b} hb {x y} hx hy hX hY hn hm => ?_⟩
  let z : Plane := ⟨AffineLine.of x hx,AffineLine.of y hy⟩
  obtain ⟨hz,hb'⟩ := square_cost hb z hX hY
  have hd : PeriodSquare.pair.pointOrbitRank z ≤ 1 := by
    rw [pointRank_eq,pairRank_le_one_iff]
    exact Or.inr (Or.inr hm)
  have hh : V.intrinsicHeight (M.pointsOf (fun _ => z) 0) ≤ b^(4*t) := by
    rw [pow_mul]
    exact (ht z hd hz).trans (Nat.pow_le_pow_left hb' _)
  exact hN hb (factors.avoids z) (hk hb z hX hY) (length_at_point V z) hh 0 1 hn hm

theorem determinantBound_iff_square_drop :
    DeterminantBound ↔ PeriodSquare.pair.ArithmeticPointHeightBound {z | PeriodSquare.pair.pointOrbitRank z ≤ 1} :=
  ⟨fun h => presentation_square.height costs_square h _,determinantBound_of_square⟩

theorem determinantBound_iff_square :
    DeterminantBound ↔ PeriodSquare.pair.ArithmeticPointHeightBound Set.univ := by
  refine ⟨fun h => presentation_square.height costs_square h _,?_⟩
  rintro ⟨k,hk⟩
  exact determinantBound_of_square ⟨k,fun x _ => hk x (Set.mem_univ _)⟩

end
end ZilberPink.Legendre.IsogenyHeight
