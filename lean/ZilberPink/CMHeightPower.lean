import ZilberPink.CMHeightTuple
import ZilberPink.CMHeightSlots
import ZilberPink.EllipticFactorLine
import ZilberPink.EllipticFactorSquare

/-!
# Height of CM points in external powers

The parameter model is arbitrary and stable over the algebraic
numbers. The number of slots is fixed. The exponent is uniform
in the points and in all coincidences between their CM fields.
-/

namespace ZilberPink.Legendre

open Coordinates Precision
noncomputable section

variable (D : ModelObj)
section
variable (B : ModelObj) {w : ℤ} {U : WeightedVariation B.M w} {S : Set B.X}

theorem CM.HasGradeBound.power (h : CM.HasGradeBound U.V S)
    (hD : D.M.StableOverAlgebraics) (hB : B.M.StableOverAlgebraics) (k : ℕ) :
    CM.HasGradeBound (D.joint B U k).V {x | ∀ i, D.slot B k i x ∈ S} := by
  obtain ⟨Q,t,ht⟩ := h
  obtain ⟨N,hN⟩ := D.slot_pointBudget B hD hB k
  apply CM.hasGradeBound_sum
  intro W hW
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hW
  refine ⟨Q,N*t,fun x hx he => ?_⟩
  rw [pow_mul]
  obtain ⟨hy,hb⟩ := hN x he i
  exact (ht _ (hx i) hy).mono (Nat.pow_le_pow_left hb t)

end

theorem Factors.standard_power_height (hD : D.M.StableOverAlgebraics) (k : ℕ) :
    (D.joint line standard k).V.ArithmeticPointHeightBound
      {x | ∀ i, AffineLine.coord (D.slot line k i x) ∈ exceptional} := by
  have h : CM.HasGradeBound standard.V {x | AffineLine.coord x ∈ exceptional} :=
    usual_discriminantBound.grade.mono (fun x hx => by simpa [usual,shifted] using hx)
  exact (h.power D line hD stable_line k).point_height

namespace PeriodSquare

private theorem chart_valid (x : Plane) : M.rep x (Segre.index 0 0) ≠ 0 :=
  (L.segre_nonzero_iff L).mpr ⟨by simp [L],by simp [L]⟩

theorem first_discriminantBound : A.HasDiscriminantBound := by
  refine A.discriminantBound_of_coordinates stable_plane fun x =>
    ⟨Segre.index 0 0,Segre.index 1 0,chart_valid x,?_⟩
  exact (show A.f x = L.chart 0 x.fst 1 by simp [A,parameter,L]).trans
    (congrFun (L.segre_chart_col L (i:=0) (j:=0) (u:=x) (by simp [L])).symm 1)

theorem second_discriminantBound : B.HasDiscriminantBound := by
  refine B.discriminantBound_of_coordinates stable_plane fun x =>
    ⟨Segre.index 0 0,Segre.index 0 1,chart_valid x,?_⟩
  exact (show B.f x = L.chart 0 x.snd 1 by simp [B,parameter,L]).trans
    (congrFun (L.segre_chart_row L (i:=0) (j:=0) (u:=x) (by simp [L])).symm 1)

theorem pair_gradeBound :
    CM.HasGradeBound weightedPair.V {x | AffineLine.coord x.fst ∈ exceptional ∧ AffineLine.coord x.snd ∈ exceptional} :=
  first_discriminantBound.grade.directSum second_discriminantBound.grade rfl

theorem pair_point_height :
    pair.ArithmeticPointHeightBound {x | AffineLine.coord x.fst ∈ exceptional ∧ AffineLine.coord x.snd ∈ exceptional} :=
  pair_gradeBound.point_height

theorem power_point_height (hD : D.M.StableOverAlgebraics) (k : ℕ) :
    (D.joint plane weightedPair k).V.ArithmeticPointHeightBound
      {x | ∀ i, AffineLine.coord (D.slot plane k i x).fst ∈ exceptional ∧
        AffineLine.coord (D.slot plane k i x).snd ∈ exceptional} :=
  (pair_gradeBound.power D plane hD stable_plane k).point_height

end PeriodSquare
end
end ZilberPink.Legendre
