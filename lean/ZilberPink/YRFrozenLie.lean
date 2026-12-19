import ZilberPink.YRFrozen
import ZilberPink.YRMoving
import ZilberPink.ASRecover

/-!
# Recovering the moving Lie algebra from the restricted square

The action is negative right multiplication by the adjoint.
Its image is the entire monodromy Lie algebra of the
restricted square. Passing to a finite-index subgroup of
the loops preserves this image.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Set Arithmetic EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z) (B : D.moving.variation.SquareSpan z hs)

noncomputable def frozenAction : Vec D.s →ₗ[ℂ] Mat B.s := -(B.rightAction.comp (D.E.adjointMap ℂ))

theorem frozenAction_apply (v : Vec D.s) : D.frozenAction B v = -B.rightAction (D.E.adjointMap ℂ v) := rfl

theorem adjointMap_mem_loopSpan (v : Vec D.s) : D.E.adjointMap ℂ v ∈ D.moving.variation.loopSpan z :=
  D.moving.variation.lie_le_loopSpan z (D.adjointMap_mem_monodromyLie v)

theorem evalSeed_frozenAction (v : Vec D.s) : B.evalSeed (D.frozenAction B v) = -D.E.adjointMap ℂ v := by
  rw [frozenAction_apply, map_neg, B.evalSeed_rightAction (D.adjointMap_mem_loopSpan v)]

theorem frozenAction_injective : Function.Injective (D.frozenAction B) := by
  intro v w h
  have he := congrArg B.evalSeed h
  rw [D.evalSeed_frozenAction B, D.evalSeed_frozenAction B] at he
  exact D.adjointMap_injective ℂ (neg_injective he)

theorem frozenAction_br (x y : Vec D.s) :
    D.frozenAction B (D.E.br ℂ x y) =
      D.frozenAction B x * D.frozenAction B y - D.frozenAction B y * D.frozenAction B x := by
  simp only [frozenAction_apply, D.E.adjoint_br ℂ D.moving_br_matrix, map_sub,
    B.rightAction_mul _ (D.adjointMap_mem_loopSpan x), B.rightAction_mul _ (D.adjointMap_mem_loopSpan y),
    neg_mul_neg, neg_sub]

theorem adjointMap_range :
    (D.E.adjointMap ℂ).range = lieSpace (D.moving.variation.rational_algebraicMonodromy z) := by
  refine le_antisymm ?_ fun A hA => ?_
  · rintro _ ⟨x,rfl⟩
    exact D.adjointMap_mem_monodromyLie x
  have hm : pack A ∈ D.moving.variation.monodromySpace z :=
    (pack_mem_lieSubspace (D.moving.variation.rational_algebraicMonodromy z)).mpr hA
  rw [← D.bracketMatrix_range, ← D.E.structureMatrix_complex] at hm
  obtain ⟨v,hv⟩ := hm
  exact ⟨v,(congrArg unpack hv).trans (unpack_pack A)⟩

theorem frozenAction_range :
    (D.frozenAction B).range = lieSpace (B.frozen.rational_algebraicMonodromy z) := by
  rw [← B.frozen_lie_eq, ← D.adjointMap_range]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,rfl⟩
    rw [frozenAction_apply, ← map_neg, ← map_neg]
    exact ⟨_,⟨-x,rfl⟩,rfl⟩
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  exact ⟨-x,by rw [frozenAction_apply, map_neg, map_neg, neg_neg]⟩

theorem frozenAction_range_finiteIndex {Δ : Subgroup (RationalChange B.s)}
    (hΔ : Δ ≤ B.frozen.monodromyGroup z) (hi : Δ.relIndex (B.frozen.monodromyGroup z) ≠ 0) :
    (D.frozenAction B).range = lieSpace (rational_matrixClosure Δ) := by
  rw [D.frozenAction_range]
  apply SetLike.coe_injective
  exact (lie_matrixClosure_eq hΔ hi).symm

noncomputable def frozenMatrix : Matrix (Fin (B.s * B.s)) (Fin D.s) ℂ :=
  LinearMap.toMatrix' ((unpackEquiv B.s).symm.toLinearMap.comp (D.frozenAction B))

theorem frozenMatrix_mulVec (x : Vec D.s) : (D.frozenMatrix B).mulVec x = pack (D.frozenAction B x) :=
  LinearMap.toMatrix'_mulVec _ _

theorem frozenMatrix_injective : Function.Injective (D.frozenMatrix B).mulVec := by
  intro x y h
  rw [D.frozenMatrix_mulVec B, D.frozenMatrix_mulVec B] at h
  exact D.frozenAction_injective B ((unpackEquiv B.s).symm.injective h)

theorem frozenMatrix_integral :
    ∃ P : Matrix (Fin (B.s * B.s)) (Fin D.s) ℤ, P.map (Int.castRingHom ℂ) = D.frozenMatrix B := by
  let T := fun j => unpack (D.E.structureMatrix.col j)
  refine ⟨fun i j => pack (-B.sandwichInt (T j) 1) i, Matrix.ext fun i j => ?_⟩
  have he := D.frozenMatrix_mulVec B (Pi.single j 1)
  rw [Matrix.mulVec_single_one, D.frozenAction_apply] at he
  have hh : D.E.adjointMap ℂ (Pi.single j 1) = (T j).map (Int.castRingHom ℂ) := by
    change unpack ((D.E.structureMatrix.map (Int.castRingHom ℂ)).mulVec _) = _
    rw [Matrix.mulVec_single_one]
    rfl
  have hc := B.sandwichMatrix_cast ℂ (T j) 1
  rw [Matrix.map_one _ (map_zero _) (map_one _)] at hc
  change ((pack (-B.sandwichInt (T j) 1) i : ℤ) : ℂ) = (D.frozenMatrix B).col j i
  rw [he,hh]
  change ((-(pack (B.sandwichInt (T j) 1) i) : ℤ) : ℂ) = -(pack (B.sandwichMatrix ℂ _ 1) i)
  rw [hc,Int.cast_neg]
  rfl

end ZilberPink.Coordinates.Variation.MonodromySplit
