import ZilberPink.DyadicPullBelyi
import ZilberPink.FrickeIdealResidual
import ZilberPink.AdjointMeridianSmall

/-! Actual residual moving systems suffice for both the ordinary and dyadic arithmetic tests. -/

namespace ZilberPink.RiemannCover

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine Fuchsian Arithmetic Inertia
local notation "P" => Fricke.points

variable {r : ℕ} {x : Space P} {V : Variation (model P) r}
  (hx : IsAlgebraic ℚ (planePoint x).val) (D : V.MonodromySplit (smooth P) x)

theorem residual_or_both :
    ThreePointResidualTest x D.moving.variation ∨
      (ArithmeticConnection V ∧ HodgeReturns algebraic_zero_one hx V) := by
  classical
  let W := D.moving.variation
  have lift (h : ArithmeticConnection V ∧ HasAdjoint algebraic_zero_one hx D) :
      ArithmeticConnection V ∧ HodgeReturns algebraic_zero_one hx V :=
    ⟨h.1,(hasAdjoint_iff_original_returns _ _ D).mp h.2⟩
  by_cases hl : D.s ≤ 3
  · exact Or.inr (lift (GroupRigidity.three_point_small_monodromy hx D (by rw [←D.rank_eq];omega)))
  by_cases hp : W.data.p (whole (Space P)) = 0
  · have h := W.finite_monodromy_of_period_zero (smooth P) hp x
    exact Or.inr (lift ⟨(ArithmeticConnection.iff_moving D algebraic_zero_one).mpr
        (.of_period_zero algebraic_zero_one hp),
      (hasAdjoint_iff _ hx D).mpr (W.finite_dyadic_of_finite_monodromy (smooth P)
        (AffineLine.galoisAction_apply_continuous algebraic_zero_one hx) h)⟩)
  by_cases hi : InvariantSmallIdeals D x
  · exact Or.inr (lift (GroupRigidity.three_point_ideals hx D hi))
  by_cases hj : ∀ (n : ℕ) (b : MeridianCircuit (planePoint x) n),
      2*D.s < ∑ i, (W.loopMatrices (classicalLine P) (planePoint x) (b.loop i) - 1).rank
  · have hz : 0 ≤ W.data.p (whole (Space P)) := Int.natCast_nonneg _
    have hd : W.data.p (whole (Space P)) ≤ 1 := (W.period_le_sdim _).trans_eq (sdim_whole P)
    have h1 : W.data.p (whole (Space P)) = 1 := by omega
    have hm := V.monodromy_dimensions (smooth P) x
    rw [← D.rank_eq] at hm
    exact Or.inl ⟨⟨hm.resolve_left hl,rfl,D.fullLie,h1,r,V,D,rfl,HEq.rfl⟩,hj,r,V,D,rfl,HEq.rfl,hi⟩
  push Not at hj
  obtain ⟨n,b,hb⟩ := hj
  exact Or.inr (lift (GroupRigidity.arithmetic_and_adjoint D algebraic_zero_one hx b hb))

end
end ZilberPink.RiemannCover
