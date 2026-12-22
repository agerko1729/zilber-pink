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

/-- Decompose while retaining a condition inherited by Lie partitions.
The terminal case may replace a system by its moving adjoint. -/
theorem decompose_with (P Q : WeightedVariation B.M 0 → Prop)
    (part : ∀ U, P U → ∀ D : U.V.LiePartition (A:=B) z,
      P D.first.weighted ∧ P D.second.weighted)
    (finish : ∀ U, P U → U.V.FullMonodromyLie B.smooth z → U.V.monodromyDimension z = U.r →
      0 < U.r → U.V.NoProperAdjointSubspace (A:=B) z →
      ∃ T, Q T ∧ T.r = U.r ∧ Preserves (B:=B) U T)
    (U : WeightedVariation B.M 0) (hg : P U) (hf : U.V.FullMonodromyLie B.smooth z)
    (hr : U.V.monodromyDimension z = U.r) (hp : 0 < U.r) :
    ∃ L : List (WeightedVariation B.M 0), (∀ T ∈ L, Q T) ∧
      (sum L).r = U.r ∧ Preserves (B:=B) U (sum L) := by
  generalize he : U.r = n
  induction n using Nat.strong_induction_on generalizing U with
  | h n ih =>
    by_cases hu : U.V.NoProperAdjointSubspace (A:=B) z
    · obtain ⟨T,hT,ht,h⟩ := finish U hg hf hr hp hu
      refine ⟨[T], by simpa using hT, ?_⟩
      rw [sum_singleton]
      exact ⟨ht.trans he,h⟩
    obtain ⟨D⟩ := Variation.exists_partition hu
    have ha := (D.ranks.trans hr).trans he
    have hs : D.s < n := by have := D.tpos;omega
    have ht : D.t < n := by have := D.spos;omega
    obtain ⟨K,hK,hk,h₁⟩ := ih D.s hs D.first.weighted (part U hg D).1
      (D.first.fullLie_of_monodromy_le (A:=B) (le_sup_left.trans D.full.le))
      (D.first.monodromyDimension_of_split (A:=B) D.second D.full D.disjoint) D.spos rfl
    obtain ⟨L,hL,hl,h₂⟩ := ih D.t ht D.second.weighted (part U hg D).2
      (D.second.fullLie_of_monodromy_le (A:=B) (le_sup_right.trans D.full.le))
      (D.second.monodromyDimension_of_split (A:=B) D.first ((sup_comm _ _).trans D.full) D.disjoint.symm) D.tpos rfl
    refine ⟨K++L,fun _ h => (List.mem_append.mp h).elim (hK _) (hL _),?_⟩
    rw [sum_append]
    exact ⟨(congrArg₂ (· + ·) hk hl).trans ha,(partition hf D).trans (h₁.plus h₂)⟩

theorem decompose (U : WeightedVariation B.M 0) (hf : U.V.FullMonodromyLie B.smooth z)
    (hr : U.V.monodromyDimension z = U.r) (hp : 0 < U.r) :
    ∃ L : List (WeightedVariation B.M 0), (∀ T ∈ L, Factor (B:=B) z T) ∧
      (sum L).r = U.r ∧ Preserves U (sum L) := by
  refine decompose_with (fun _ => True) (Factor (B:=B) z) (by simp) ?_ U trivial hf hr hp
  intro T _ hT hdim hpos hu
  obtain ⟨D⟩ := T.V.exists_monodromySplit_smooth B.smooth z
  have hD := D.rank_eq.trans hdim
  exact ⟨D.moving.weighted, factor_of_adjoint D (by omega) hu, hD, moving hT D⟩

/-- Reattach the stationary part after decomposing the moving adjoint. -/
theorem list_with (Q : WeightedVariation B.M 0 → Prop)
    (hdec : ∀ (D : V.MonodromySplit B.smooth z), 0 < D.s →
      ∃ L : List (WeightedVariation B.M 0), (∀ T ∈ L, Q T) ∧
        Preserves (B:=B) D.moving.weighted (sum L)) :
    ∃ (L : List (WeightedVariation B.M 0)) (C : WeightedVariation B.M 0),
      (∀ T ∈ L, Q T) ∧ C.V.data.p (whole B.X) = 0 ∧
        Preserves (B:=B) V.asWeighted (sum (L ++ [C])) := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth B.smooth z
  have h := Preserves.joint (B:=B) (U:=V.asWeighted) D
  by_cases hp : 0 < V.data.p (whole B.X)
  · have hs : 0 < D.s := by
      rw [D.rank_eq]
      exact lt_of_lt_of_le (by decide) (V.monodromyDimension_ge_three B.smooth hp z)
    obtain ⟨L,hL,he⟩ := hdec D hs
    refine ⟨L, D.fixed.weighted, hL, D.zero, ?_⟩
    rw [sum_append, sum_singleton]
    exact h.trans (he.plus ⟨.refl _, fun _ => rfl⟩)
  refine ⟨[], D.joint, by simp, ?_, ?_⟩
  · exact le_antisymm ((h.represents.period_le B.smooth _).trans (le_of_not_gt hp)) (Int.natCast_nonneg _)
  simpa only [List.nil_append, sum_singleton] using h

end
end ZilberPink.Coordinates.IrreducibleFactors
