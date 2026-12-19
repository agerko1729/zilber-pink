import ZilberPink.CMHeightBudget
import ZilberPink.PointSheetCost
import ZilberPink.SPPowerArithmetic

/-!
# Cost of an arithmetic point under Segre slot projections

Normalized coordinates in any slot form a subtuple of
normalized coordinates on a suitable chart of the power.
-/

namespace ZilberPink

open Coordinates
noncomputable section

theorem Precision.Locus.ArithmeticCost.restrict {n m d h : ℕ} {x : Vec n}
    (hx : ArithmeticCost x d h) (f : Fin m → Fin n) : ArithmeticCost (x ∘ f) d h := by
  obtain ⟨J,hJ,hg,hm,hd,hh⟩ := hx
  refine ⟨J,hJ,hg,fun i => hm (f i),hd,?_⟩
  intro E hE he v hv i
  letI := hE
  let u := fun j => (⟨x j,he (hm j)⟩ : E)
  rw [show v i = u (f i) from Subtype.ext (congrFun hv i)]
  exact hh E he u rfl _

namespace Coordinates.ModelObj

open ProjectiveModel Precision Segre Legendre
variable (D B : ModelObj)

theorem slot_chart_restriction (k : ℕ) (i : Fin k) (x : (D.power B k).X)
    (j : Fin B.n) (hj : B.M.rep (D.slot B k i x) j ≠ 0) :
    ∃ (v : Fin (D.power B k).n) (f : Fin B.n → Fin (D.power B k).n),
      (D.power B k).M.rep x v ≠ 0 ∧ B.M.chart j (D.slot B k i x) = (D.power B k).M.chart v x ∘ f := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    let N := (D.power B k).M
    induction i using Fin.cases with
    | zero =>
      obtain ⟨u,hu⟩ := exists_nonzero (N.nonzero x.fst)
      exact ⟨index u j,index u,(N.segre_nonzero_iff B.M).mpr ⟨hu,hj⟩,(N.segre_chart_row B.M hu).symm⟩
    | succ i =>
      obtain ⟨u,f,hu,he⟩ := ih i x.fst hj
      obtain ⟨v,hv⟩ := exists_nonzero (B.M.nonzero x.snd)
      refine ⟨index u v,fun j => index (f j) v,(N.segre_nonzero_iff B.M).mpr ⟨hu,hv⟩,?_⟩
      exact he.trans (congrArg (· ∘ f) (N.segre_chart_col B.M (i:=u) (u:=x) hv).symm)

theorem slot_pointBudget (hD : D.M.StableOverAlgebraics) (hB : B.M.StableOverAlgebraics) (k : ℕ) :
    ∃ N : ℕ, ∀ x, Chow.DefinedOverAlgebraics (D.power B k).M.chow {x} → ∀ i,
      Chow.DefinedOverAlgebraics B.M.chow {D.slot B k i x} ∧
        pointBudget B.M (D.slot B k i x) ≤ pointBudget (D.power B k).M x ^ N := by
  obtain ⟨N,hN⟩ := (D.power_stable B hD hB k).point_cost_of_chartCost
  refine ⟨N+3,fun x hx i => ?_⟩
  let b := pointBudget (D.power B k).M x
  let y := D.slot B k i x
  obtain ⟨j,hj⟩ := exists_nonzero (B.M.nonzero y)
  obtain ⟨v,f,hv,he⟩ := D.slot_chart_restriction B k i x j hj
  have hc : Locus.ArithmeticCost (B.M.chart j y) (b^N) (b^N) := he.symm ▸ (hN x hx v hv).restrict f
  have hh := B.M.point_chartBounded_of_cost hj hc
  have hy := hB.defined_of_chartBounded hh
  have ht := (B.M.chartCost_le_iff hy _).mpr hh
  have hb : 2 ≤ b := two_le_pointBudget _ _
  have hl : 1 ≤ b^N := one_le_pow₀ (by omega)
  refine ⟨hy,?_⟩
  change 2+B.M.chartCost (B.M.pointsOf (fun _ => y) 0) ≤ b^(N+3)
  rw [pow_add]
  exact (show 2+B.M.chartCost (B.M.pointsOf (fun _ => y) 0) ≤ b^N * 8 by omega).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 3))

end Coordinates.ModelObj
end
end ZilberPink
