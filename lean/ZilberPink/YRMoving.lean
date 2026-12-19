import ZilberPink.YRRational
import ZilberPink.AZBracketGroup
import ZilberPink.MRSpan

/-!
# Rigidity of the moving Lie system

A bracket automorphism commuting with the adjoint action
is the identity. For complex matrices commutation with
a finite-index subgroup of the loops suffices. For rational
matrices one flag germ suffices.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Set Arithmetic EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z)

theorem adjointMap_injective (K : Type*) [Field K] [CharZero K] :
    Function.Injective (D.E.adjointMap K) := by
  intro x y h
  apply sub_eq_zero.mp
  refine (D.nondegenerate_killing K).1 _ fun v => ?_
  rw [D.E.killing_apply, map_sub, h, sub_self, zero_mul, Matrix.trace_zero]

theorem eq_one_of_commute_adjoint {K : Type*} [Field K] [CharZero K] {T : Square K D.s}
    (hd : T.det ≠ 0) (hb : D.E.PreservesBracket T) (hc : ∀ v, Commute (D.E.adjointMap K v) T) : T = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [Matrix.one_mulVec]
  apply D.adjointMap_injective K
  have h : D.E.adjointMap K (T.mulVec x) * T = D.E.adjointMap K x * T := by
    rw [(hc x).eq]
    apply Matrix.ext_iff_mulVec.mpr
    intro y
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, D.E.adjoint_mulVec, D.E.adjoint_mulVec, hb]
  have he := congrArg (· * T⁻¹) h
  simpa only [mul_assoc, T.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hd), mul_one] using he

theorem adjointMap_mem_monodromyLie (x : Vec D.s) :
    D.E.adjointMap ℂ x ∈ lie (D.moving.variation.algebraicMonodromy z) := by
  apply (pack_mem_lieSubspace (D.moving.variation.rational_algebraicMonodromy z)).mp
  change pack (D.E.adjointMap ℂ x) ∈ D.moving.variation.monodromySpace z
  rw [← D.bracketMatrix_range, ← D.E.structureMatrix_complex]
  exact ⟨x, (pack_unpack _).symm⟩

theorem eq_one_of_commute_finiteIndex {T : Mat D.s} (hd : T.det ≠ 0) (hb : D.E.PreservesBracket T)
    {Δ : Subgroup (RationalChange D.s)} (hΔ : Δ.relIndex (D.moving.variation.monodromyGroup z) ≠ 0)
    (hc : ∀ e ∈ Δ, Commute e.l T) : T = 1 := by
  apply D.eq_one_of_commute_adjoint hd hb
  have hl := lie_matrixClosure_subset (rational_matrixClosure Δ) hΔ (fun _ h => mem_matrixClosure Δ h.1)
  let U := Submodule.span ℂ (RationalChange.l '' (Δ : Set (RationalChange D.s)))
  have ht : matrixClosure Δ ⊆ (U : Set (Mat D.s)) :=
    fun _ h => MatrixWords.affine_mem_span h.2
  intro v
  refine commutes_on_span T ?_ (lie_subset_submodule ht (hl (D.adjointMap_mem_monodromyLie v)))
  rintro _ ⟨e,he,rfl⟩
  exact hc e he

theorem eq_one_of_rational_flagGerm (e : RationalChange D.s)
    (h : D.moving.variation.FlatFlagGerm z z e.l) (hb : D.E.PreservesBracket e.l) : e.l = 1 := by
  apply D.eq_one_of_commute_adjoint e.det_left_ne_zero hb
  intro v
  have hv := D.adjointMap_mem_monodromyLie v
  have he : D.E.adjointMap ℂ v ∈ lieSpace (D.moving.variation.rational_genericGroup hs z) := by
    rw [← D.fullLie]
    exact hv
  refine commutes_on_span e.l ?_ (lie_subset_submodule (Submodule.subset_span (R := ℂ)) he)
  exact fun _ ht => D.moving.variation.commute_genericGroup_of_flatFlagGerm hs e h ht

end ZilberPink.Coordinates.Variation.MonodromySplit
