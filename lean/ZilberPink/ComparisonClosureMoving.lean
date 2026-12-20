import ZilberPink.ComparisonClosurePowers
import ZilberPink.ComparisonAdjointTests
import ZilberPink.ComparisonTracePowers
import ZilberPink.ResolvedComparisons

/-!
# Height comparison on moving systems over a different base

A loop comparison or representations on a nonmeagre set
suffice to measure the moving adjoint on the new base.
No height estimate on the constant summands is needed.
-/

namespace ZilberPink.Coordinates

open Set EndHodge
noncomputable section

variable {S B : ModelObj} {r s : ℕ} {z : S.X}

theorem Variation.moving_end_quotient_of_nonmeagre {V : Variation S.M r} {W : Variation S.M s}
    (h : ¬ IsMeagre (S.M.value ⁻¹' {x | V.RepresentsAt W x})) (D : W.MonodromySplit S.smooth z) :
    V.endomorphisms.LocalHodgeQuotient D.moving.variation := by
  obtain ⟨C⟩ := D.moving.variation.exists_monodromySplit_smooth S.smooth z
  have he : C.E.space = lieSubspace (D.moving.variation.rational_genericGroup S.smooth z) := by
    rw [C.monodromy]
    exact congrArg subspace D.fullLie
  have hm : ¬ IsMeagre (S.M.value ⁻¹' {x | V.RepresentsAt D.moving.variation x}) := by
    intro ha
    apply h
    apply ha.mono
    intro y hy
    exact Variation.RepresentsAt.trans hy ((W.endSubsystem_representation S.smooth z D.moving).representsAt _)
  exact (Variation.generic_end_quotient_of_nonmeagre hm C.moving he).trans (D.moving_subobject C).quotient

namespace ModelObj

variable {w v : ℤ} {U : WeightedVariation S.M w} {W : WeightedVariation S.M v} {V : WeightedVariation B.M w}

theorem HeightPowers.end_quotient (hu : S.HeightPowers U) (hS : S.M.StableOverAlgebraics)
    {T : WeightedVariation S.M 0} (hq : U.V.endomorphisms.LocalHodgeQuotient T.V) :
    S.HeightPowers T := by
  intro k
  let hs := (origin.power S k).smooth
  have h := origin.end_quotient_joint S (V:=U) (W:=T) hq k
  apply ((origin.joint S T k).V.hasHeightComparison_iff_intrinsic hs (origin.power_stable S origin_stable hS k)).mpr
  exact h.arithmetic_height hs ((hu k).endomorphisms hs)

variable {hB : B.M.StableOverAlgebraics} (h : B.ArithmeticPullbacks V hB S U)
    (hS : S.M.StableOverAlgebraics) (D : W.V.MonodromySplit S.smooth z)
    (he : (∃ F, U.V.LoopMap W.V z F) ∨ ¬ IsMeagre (S.M.value ⁻¹' {x | U.V.RepresentsAt W.V x}))
    (hv : B.HeightPowers V)
include h hS he hv

theorem ArithmeticPullbacks.moving_heightPowers : S.HeightPowers D.moving.weighted := by
  apply (h.heightPowers hS hv).end_quotient hS
  rcases he with ⟨F,hF⟩ | hr
  · exact hF.end_quotient D
  exact Variation.moving_end_quotient_of_nonmeagre hr D

theorem ArithmeticPullbacks.finite_of_moving_jets
    (ht : ∀ k, let A := origin.power S k
      let T := (origin.joint S D.moving.weighted k).V
      ∀ K, Chow.DefinedOverAlgebraics A.M.chow K → T.HasDropJetPatches K ∧ A.OptimalBoundaryComparison T K) :
    S.ArithmeticJointFinite W := by
  have hj : S.DropJetPowers D.moving.weighted := by
    intro k A T K hK
    obtain ⟨hd,hc⟩ := ht k K hK
    have hm := (h.moving_heightPowers hS D he hv k).polynomial A.smooth
    refine ⟨hd,?_,hc⟩
    obtain ⟨d,hb⟩ := hm
    exact ⟨d,fun Z hZ => hb Z hZ.1.2⟩
  exact (S.arithmeticJointFinite_iff_powers W hS).mpr ((S.ordinaryPowerFinite_iff_moving hS W D).mpr (hj.finite hS))

end ModelObj
end
end ZilberPink.Coordinates
