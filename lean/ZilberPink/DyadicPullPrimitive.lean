import ZilberPink.DyadicPullResidual
import ZilberPink.DyadicPullPartition

/-! Common lists of rationally irreducible three-point tests up to any given monodromy dimension. -/

namespace ZilberPink.RiemannCover

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine Fuchsian Arithmetic
local notation "P" => Fricke.points
local notation "hp" => algebraic_zero_one

variable {x : Space P} (hx : IsAlgebraic ℚ (planePoint x).val)

def PrimitiveResidual {r : ℕ} (x : Space P) (W : Variation (model P) r) : Prop :=
  ThreePointResidualTest x W ∧ W.monodromyDimension x = r ∧
    W.RationallyIrreducible (A:=ClosedFamily.plane P) x

theorem exists_primitive_residual_tests :
    ∃ L : ∀ n, Finset (Variation (model P) n),
      (∀ n W, W ∈ L n → PrimitiveResidual x W) ∧
      ∀ (N : ℕ),
        ((∀ j ≤ N, ∀ W ∈ L j, ArithmeticConnection W) ↔
          ∀ r (V : Variation (model P) r), V.monodromyDimension x ≤ N → ArithmeticConnection V) ∧
        ((∀ j ≤ N, ∀ W ∈ L j, HodgeReturns hp hx W) ↔
          ∀ r (V : Variation (model P) r), V.monodromyDimension x ≤ N → HodgeReturns hp hx V) := by
  classical
  let e := Homeomorph.refl (model P).Points
  let w := (model P).point x
  obtain ⟨S,hs,hg⟩ := (model P).finite_alphabet (smooth P) w
  choose L hL hr using fun n => TraceBound.finite_representatives (smooth P) e w n hs hg
    {W : Variation (model P) n | PrimitiveResidual x W}
  refine ⟨L,fun n W h => hL n h,fun N => ?_⟩
  let A := ∀ j ≤ N, ∀ W ∈ L j, ArithmeticConnection W
  let B := ∀ j ≤ N, ∀ W ∈ L j, HodgeReturns hp hx W
  have H (n : ℕ) : n ≤ N → ∀ r (U : Variation (model P) r), U.monodromyDimension x = n →
      (A → ArithmeticConnection U) ∧ (B → HodgeReturns hp hx U) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn r U hu
      by_cases hU : U.NoProperAdjointSubspace (A:=ClosedFamily.plane P) x
      · obtain ⟨E⟩ := U.exists_monodromySplit_smooth (smooth P) x
        rcases residual_or_both hx E with hm | h
        swap
        · exact ⟨fun _ => h.1,fun _ => h.2⟩
        let W := E.moving.variation
        have hW : PrimitiveResidual x W :=
          ⟨hm,E.moving_rank_at (A:=ClosedFamily.plane P) x,E.rationallyIrreducible (A:=ClosedFamily.plane P) hU⟩
        obtain ⟨T,ht,he⟩ := hr E.s W hW
        have hj := (E.rank_eq.trans hu).le.trans hn
        constructor
        · intro h
          apply (ArithmeticConnection.iff_moving E hp).mpr
          obtain ⟨C⟩ := W.rationalIso_of_pointed T e w (smooth P) he
          exact Legendre.ModularDescent.arithmetic_of_flat hp (h _ hj T ht) C.change C.flat
        intro h
        exact (hodgeReturns_moving_iff hp hx E).mp
          ((hodgeReturns_iff_of_equalLoopTraces hp hx (W.equalLoopTraces_of_pointed T e w he)).mpr (h _ hj T ht))
      obtain ⟨D⟩ := Variation.exists_partition hU
      have hh := D.ranks.trans hu
      have h₁ : D.s < n := by have := D.tpos;omega
      have h₂ : D.t < n := by have := D.spos;omega
      have f := ih D.s h₁ (h₁.le.trans hn) D.s D.first.variation
        (D.first.monodromyDimension_of_split (A:=ClosedFamily.plane P) D.second D.full D.disjoint)
      have g := ih D.t h₂ (h₂.le.trans hn) D.t D.second.variation
        (D.second.monodromyDimension_of_split (A:=ClosedFamily.plane P) D.first ((sup_comm _ _).trans D.full) D.disjoint.symm)
      exact ⟨fun h => (ScottMotion.arithmetic_iff_omissions hp hx).mpr (PrimitiveMotion.of_partition D
          ((ScottMotion.arithmetic_iff_omissions hp hx).mp (f.1 h)) ((ScottMotion.arithmetic_iff_omissions hp hx).mp (g.1 h))),
        fun h => hodgeReturns_of_partition hp hx D (f.2 h) (g.2 h)⟩
  exact ⟨⟨fun h r V hV => (H _ hV r V rfl).1 h,fun h _ hj W hW => h _ W ((hL _ hW).2.1.le.trans hj)⟩,
    ⟨fun h r V hV => (H _ hV r V rfl).2 h,fun h _ hj W hW => h _ W ((hL _ hW).2.1.le.trans hj)⟩⟩

end
end ZilberPink.RiemannCover
