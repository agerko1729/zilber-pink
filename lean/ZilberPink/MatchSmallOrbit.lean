import ZilberPink.MatchPowerRepresentation

/-!
# Optimal finiteness from powers up to the source orbit dimension
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open PairGain WeightedVariation ModelObj
namespace ShortPower

variable {A B : ModelObj} {w : ℤ}

variable {V : WeightedVariation A.M w} {W : WeightedVariation B.M w}

theorem Matches.finite_of_orbit (h : Matches V W)
    (hf : ∀ j : ℕ, (j:ℤ) ≤ V.V.data.a (whole A.X) → (origin.joint B W j).V.FiniteOptima) :
    V.V.FiniteOptima := by
  let I := {j : ℕ // (j:ℤ) ≤ V.V.data.a (whole A.X)}
  apply V.finiteOptima_of_countable_matches (fun j : I => origin.power B j.val) (fun j => origin.joint B W j.val)
  · exact fun j => hf j.val j.property
  intro x
  obtain ⟨j,hj,y,hy⟩ := Matches.short V W h x
  have he : V.V.pointOrbitRank x ≤ V.V.data.a (whole A.X) :=
    (V.V.domain_isGreatest (whole A.X)).2 ⟨x,mem_univ _,rfl⟩
  exact ⟨⟨j,hj.trans he⟩,y,hy⟩

theorem Test.adjoint {d : ℕ} (h : Test d W) : Test d (MovingField.adjoint W) := by
  intro Y hY
  have he : (origin.joint B W (2*(d+1))).V.data.e =
      (origin.joint B (MovingField.adjoint W) (2*(d+1))).V.data.e := by
    funext Z
    have hg := Variation.orbit_shift_of_points (c:=0)
      (fun y => sub_eq_zero.mpr (rank_endPower origin W (2*(d+1)) y)) Z
    exact congrArg (· - sdim Z) (hg.trans (add_zero _))
  rw [←he]
  exact h Y hY

end ShortPower
end
end ZilberPink.Coordinates
