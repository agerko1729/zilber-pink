import ZilberPink.LegendrePair
import ZilberPink.ArithmeticLine
import ZilberPink.SpreadRetraction
import ZilberPink.MovingImmersiveTests

/-!
# The moving test has a weight-zero rank-six input
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

open AffineLine

abbrev base : ModelObj := ⟨Space triple,2,model triple,smooth triple⟩

theorem stable : base.M.StableOverAlgebraics := by
  apply stable_of_algebraic
  intro t ht
  simp only [triple,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact isAlgebraic_zero
  · exact isAlgebraic_one
  rw [← one_add_one_eq_two]
  exact isAlgebraic_one.add isAlgebraic_one

theorem spread (z : base.X) : Nonempty (FaithfulSpread base z) :=
  let ⟨D,_⟩ := base.exists_retracted_spread stable z
  ⟨D⟩

/-- These systems satisfy the input conditions of the open moving jet estimate. -/
theorem moving_input (z : base.X) :
    ∃ W : WeightedVariation base.M 0, W.r = 6 ∧
      (∀ x, Nonempty (FaithfulSpread base x)) ∧ W.V.FullMonodromyLie base.smooth z ∧
      4 ≤ W.r ∧ (∀ x, W.V.monodromyDimension x = W.r) ∧
      0 < W.V.data.p (whole base.X) ∧ W.V.data.p (whole base.X) = sdim (whole base.X) ∧
      W.V.data.p (whole base.X) < W.V.data.a (whole base.X) := by
  obtain ⟨D⟩ := pair.exists_monodromySplit_smooth (smooth triple) z
  obtain ⟨hr,hp,ha,hm⟩ := moving_ranks D
  have hd := sdim_whole triple
  refine ⟨D.moving.weighted,hr,spread,hm,?_,?_,?_,hp.trans hd.symm,?_⟩
  · exact le_trans (by decide : 4 ≤ 6) hr.ge
  · exact Variation.MonodromySplit.moving_rank_at (A := base) D
  · exact lt_of_lt_of_eq zero_lt_one hp.symm
  exact hp.trans_lt (lt_of_lt_of_eq (by decide : (1:ℤ) < 2) ha.symm)
end
end ZilberPink.Legendre
