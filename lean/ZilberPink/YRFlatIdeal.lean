import ZilberPink.YRFlatSpace
import ZilberPink.YRMoving

/-!
# Complex flag rigidity modulo a Lie ideal

The vectors whose adjoint endomorphisms preserve the
flag germ form an ideal. Every complex bracket
automorphism preserving the germ acts identically
modulo this ideal. In the simple case with positive
domain dimension this gives full rigidity.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Set Arithmetic EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z)

noncomputable def flatIdeal : LieIdeal ℂ (D.movingLie ℂ) where
  toSubmodule := (D.moving.variation.flatFlagSpace z).comap
    ((D.E.adjointMap ℂ).comp (D.movingLieEquiv ℂ).symm.toLinearMap)
  lie_mem := by
    intro a b hb
    obtain ⟨x,rfl⟩ := (D.movingLieEquiv ℂ).surjective a
    obtain ⟨y,rfl⟩ := (D.movingLieEquiv ℂ).surjective b
    rw [← D.movingLieEquiv_br]
    change D.E.adjointMap ℂ ((D.movingLieEquiv ℂ).symm (D.movingLieEquiv ℂ y)) ∈
      D.moving.variation.flatFlagSpace z at hb
    change D.E.adjointMap ℂ ((D.movingLieEquiv ℂ).symm (D.movingLieEquiv ℂ (D.E.br ℂ x y))) ∈
      D.moving.variation.flatFlagSpace z
    rw [LinearEquiv.symm_apply_apply] at hb ⊢
    rw [D.E.adjoint_br ℂ D.moving_br_matrix]
    exact D.moving.variation.bracket_mem_flatFlagSpace z hs (D.adjointMap_mem_monodromyLie x) hb

theorem mem_flatIdeal_iff (v : Vec D.s) :
    D.movingLieEquiv ℂ v ∈ D.flatIdeal ↔ D.E.adjointMap ℂ v ∈ D.moving.variation.flatFlagSpace z := by
  change D.E.adjointMap ℂ ((D.movingLieEquiv ℂ).symm (D.movingLieEquiv ℂ v)) ∈
    D.moving.variation.flatFlagSpace z ↔ _
  rw [LinearEquiv.symm_apply_apply]

theorem sub_mem_flatIdeal {T : Mat D.s} (hd : T.det ≠ 0) (hb : D.E.PreservesBracket T)
    (ht : D.moving.variation.FlatFlagGerm z z T) (v : Vec D.s) :
    D.movingLieEquiv ℂ (v - T.mulVec v) ∈ D.flatIdeal := by
  apply (D.mem_flatIdeal_iff _).mpr
  have he : D.E.adjointMap ℂ (T.mulVec v) * T = T * D.E.adjointMap ℂ v := by
    apply Matrix.ext_iff_mulVec.mpr
    intro y
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, D.E.adjoint_mulVec, D.E.adjoint_mulVec, hb]
  apply D.moving.variation.flatFlagSpace_cancel_right z hd ht
  rw [map_sub, sub_mul, he]
  exact D.moving.variation.bracket_mem_flatFlagSpace z hs (D.adjointMap_mem_monodromyLie v) ht

theorem flatIdeal_ne_top (ha : D.moving.variation.data.a (whole X) ≠ 0) : D.flatIdeal ≠ ⊤ := by
  intro ht
  apply ha
  apply D.moving.variation.domain_zero_of_lie_le_flatFlagSpace z hs
  rw [← D.fullLie]
  intro A hA
  have hm : pack A ∈ D.moving.variation.monodromySpace z :=
    (pack_mem_lieSubspace (D.moving.variation.rational_algebraicMonodromy z)).mpr hA
  rw [← D.bracketMatrix_range, ← D.E.structureMatrix_complex] at hm
  obtain ⟨v,hv⟩ := hm
  have he : D.E.adjointMap ℂ v = A := (congrArg unpack hv).trans (unpack_pack A)
  rw [← he, ← D.mem_flatIdeal_iff, ht]
  trivial

theorem eq_one_of_flatIdeal_bot (hi : D.flatIdeal = ⊥) {T : Mat D.s} (hd : T.det ≠ 0)
    (hb : D.E.PreservesBracket T) (ht : D.moving.variation.FlatFlagGerm z z T) : T = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [Matrix.one_mulVec]
  have hm := D.sub_mem_flatIdeal hd hb ht v
  rw [hi] at hm
  have he : D.movingLieEquiv ℂ (v - T.mulVec v) = 0 := hm
  exact (sub_eq_zero.mp ((D.movingLieEquiv ℂ).injective (he.trans (map_zero _).symm))).symm

theorem eq_one_of_simple_flagGerm [LieAlgebra.IsSimple ℂ (D.movingLie ℂ)]
    (ha : D.moving.variation.data.a (whole X) ≠ 0) {T : Mat D.s} (hd : T.det ≠ 0)
    (hb : D.E.PreservesBracket T) (ht : D.moving.variation.FlatFlagGerm z z T) : T = 1 :=
  D.eq_one_of_flatIdeal_bot ((LieAlgebra.IsSimple.eq_bot_or_eq_top _).resolve_right (D.flatIdeal_ne_top ha)) hd hb ht

end ZilberPink.Coordinates.Variation.MonodromySplit
