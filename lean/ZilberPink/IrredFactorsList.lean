import ZilberPink.IrredFactorsPreserve
import ZilberPink.SpinFullMonodromy
import ZilberPink.BFList
import ZilberPink.PointExcessRational
import ZilberPink.JointDominanceMinimal

/-!
# Decomposition into rationally irreducible moving adjoints with exact orbit dimensions
-/

namespace ZilberPink.Coordinates.IrreducibleFactors

open Function Set Filter
open scoped Topology
noncomputable section

open WeightedVariation SpinSweep
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}

/-- Irreducibility here is for rational invariant subspaces of the loop
representation. The complex simple ideals may have smaller dimensions. -/
structure Factor (z : B.X) (U : WeightedVariation B.M 0) : Prop where
  irreducible : U.V.RationallyIrreducible (A:=B) z
  full : U.V.FullMonodromyLie B.smooth z
  size : ∀ x, U.V.monodromyDimension x = U.r
  noInvariants : U.V.NoMonodromyInvariants z
  ranks : U.r = 3 ∨ U.r = 6 ∨ 8 ≤ U.r
  positive : 0 < U.V.data.p (whole B.X)

theorem factor_of_adjoint (D : V.MonodromySplit B.smooth z) (hd : 0 < D.s)
    (h : V.NoProperAdjointSubspace (A:=B) z) : Factor (B:=B) z D.moving.weighted := by
  let W := D.moving.variation
  have he : W.monodromyDimension z = D.s := D.moving_rank_at (A:=B) z
  have hp : 0 < W.data.p (whole B.X) := by
    by_contra! hn
    have ha := W.monodromyDimension_zero_of_period_zero (A:=B) z (hn.antisymm (Int.natCast_nonneg _))
    omega
  have hl := W.monodromyDimension_ge_three B.smooth hp z
  have hr := W.monodromy_dimensions B.smooth z
  exact ⟨D.rationallyIrreducible (A:=B) h,D.fullLie,D.moving_rank_at,D.noMonodromyInvariants,
    show D.s = 3 ∨ D.s = 6 ∨ 8 ≤ D.s by omega,hp⟩

theorem decompose (U : WeightedVariation B.M 0) (hf : U.V.FullMonodromyLie B.smooth z)
    (hr : U.V.monodromyDimension z = U.r) (hp : 0 < U.r) :
    ∃ L : List (WeightedVariation B.M 0), (∀ T ∈ L, Factor (B:=B) z T) ∧
      (sum L).r = U.r ∧ Preserves U (sum L) := by
  generalize he : U.r = n
  induction n using Nat.strong_induction_on generalizing U with
  | h n ih =>
    by_cases hu : U.V.NoProperAdjointSubspace (A:=B) z
    · obtain ⟨D⟩ := U.V.exists_monodromySplit_smooth B.smooth z
      have hD := D.rank_eq.trans hr
      refine ⟨[D.moving.weighted],?_,?_⟩
      · simpa only [List.mem_singleton,forall_eq] using factor_of_adjoint D (by omega) hu
      rw [sum_singleton]
      exact ⟨hD.trans he,moving hf D⟩
    obtain ⟨D⟩ := Variation.exists_partition hu
    have ha := (D.ranks.trans hr).trans he
    have hs : D.s < n := by have := D.tpos;omega
    have ht : D.t < n := by have := D.spos;omega
    obtain ⟨K,hK,hk,h₁⟩ := ih D.s hs D.first.weighted
      (D.first.fullLie_of_monodromy_le (A:=B) (le_sup_left.trans D.full.le))
      (D.first.monodromyDimension_of_split (A:=B) D.second D.full D.disjoint) D.spos rfl
    obtain ⟨L,hL,hl,h₂⟩ := ih D.t ht D.second.weighted
      (D.second.fullLie_of_monodromy_le (A:=B) (le_sup_right.trans D.full.le))
      (D.second.monodromyDimension_of_split (A:=B) D.first ((sup_comm _ _).trans D.full) D.disjoint.symm) D.tpos rfl
    refine ⟨K++L,fun _ h => (List.mem_append.mp h).elim (hK _) (hL _),?_⟩
    rw [sum_append]
    exact ⟨(congrArg₂ (· + ·) hk hl).trans ha,(partition hf D).trans (h₁.plus h₂)⟩

end
end ZilberPink.Coordinates.IrreducibleFactors
