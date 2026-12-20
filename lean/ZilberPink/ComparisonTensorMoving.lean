import ZilberPink.ComparisonTensorHeight
import ZilberPink.ComparisonImagesElliptic
import ZilberPink.AVOriginal
import ZilberPink.MOSplit

/-!
# Bounds for the moving Lie system

A marking of the original system gives a bound for the
intrinsic height in any Hodge quotient of its endomorphism
system. This includes its moving monodromy Lie algebra.
-/

namespace ZilberPink.Coordinates.Variation

open IntegralImages
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s} {hs : M.Smooth} {z : X}

theorem intrinsic_of_end_quotient (hs : M.Smooth) (h : V.endomorphisms.LocalHodgeQuotient W) (z : X) :
    ∃ d : ℕ, ∀ (Z : Subvariety X) (t : V.GenericMark z Z), W.intrinsicHeight Z ≤ (2+t.height)^d := by
  obtain ⟨d,hd⟩ := h.intrinsic_of_mark hs z
  obtain ⟨k,hk⟩ := V.endMark_height hs
  refine ⟨(3+k)*d,fun Z t => (hd Z (t.endMark hs)).trans ?_⟩
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have ha := hk z Z t
  have hb : 1 ≤ (2+t.height)^k := one_le_pow₀ (by omega)
  exact (show 2+(t.endMark hs).height ≤ 3*(2+t.height)^k by omega).trans (mul_pow_le (by omega) 3 k)

theorem MonodromySplit.intrinsic_of_mark (D : V.MonodromySplit hs z) (u : X) :
    ∃ d : ℕ, ∀ (Z : Subvariety X) (t : V.GenericMark u Z), D.moving.variation.intrinsicHeight Z ≤ (2+t.height)^d :=
  intrinsic_of_end_quotient hs (V.endSubsystem_subobject hs z D.moving).quotient u

theorem MonodromySplit.moving_intrinsicEstimate (D : V.MonodromySplit hs z) (hv : V.HasHeightComparison) (A : Set X) :
    D.moving.variation.HasIntrinsicEstimate A := by
  obtain ⟨d,hd⟩ := (V.endSubsystem_subobject hs z D.moving).quotient.arithmetic_height hs (hv.endomorphisms hs)
  exact (D.moving.variation.hasIntrinsicEstimate_iff_polynomial A).mpr ⟨d,fun Z _ hZ => hd Z hZ⟩

end
end ZilberPink.Coordinates.Variation

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates Factors IntegralImages
noncomputable section

variable {X I : Type} [Finite I] [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem intrinsic_quotient_of_frozen (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hw : V.weight = 1)
    (U : I → UpperCharts M) (hU : ∀ x, MarkedBlocks V Q x (fun i => (U i).value x x))
    (h : V.LocalHodgeQuotient W ∨ V.endomorphisms.LocalHodgeQuotient W) :
    ∃ N : ℕ, ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      ∀ b : ℕ, FrozenMatches U Z b → W.intrinsicHeight Z ≤ (max (2+M.chartCost Z) b)^N := by
  obtain ⟨z⟩ := (inferInstance : Nonempty X)
  obtain ⟨d,hd⟩ := marked_height_of_frozen hs hM hw U hU z
  obtain ⟨k,hk⟩ := h.elim (fun h => h.intrinsic_of_mark hs z) (fun h => Variation.intrinsic_of_end_quotient hs h z)
  refine ⟨(3+d)*k,fun Z hZ b hb => ?_⟩
  let c := max (2+M.chartCost Z) b
  have hc : 2 ≤ c := (Nat.le_add_right ..).trans (le_max_left _ _)
  obtain ⟨t,ht⟩ := hd Z hZ b hb
  change t.height ≤ c^d at ht
  refine (hk Z t).trans ?_
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have hp : 1 ≤ c^d := one_le_pow₀ (by omega)
  exact (show 2+t.height ≤ 3*c^d by omega).trans (mul_pow_le hc 3 d)

theorem ellipticSum_quotient_height {l : ℕ} {A : Fin l → Variation M 2} (ha : ∀ i, (A i).IsElliptic)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (h : (ellipticSum ha).V.LocalHodgeQuotient W ∨ (ellipticSum ha).V.endomorphisms.LocalHodgeQuotient W) :
    ∃ N : ℕ, ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      (ellipticSum ha).V.data.p Z = (ellipticSum ha).V.data.a Z → W.intrinsicHeight Z ≤ (2+M.chartCost Z)^N := by
  obtain ⟨Q,U,hU⟩ := sum_marked_blocks ha hs
  obtain ⟨N,hN⟩ := intrinsic_quotient_of_frozen hs hM (ellipticSum ha).weight U hU h
  refine ⟨N,fun Z hZ he => ?_⟩
  simpa only [max_eq_left (Nat.zero_le _)] using hN Z hZ 0 (frozen_of_full hs (ellipticSum ha).weight hU he)

end
end ZilberPink.Legendre.IsogenyHeight
