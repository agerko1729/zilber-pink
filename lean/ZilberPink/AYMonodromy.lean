import ZilberPink.AYKilling
import ZilberPink.AMData
import ZilberPink.MLLieSemisimple

/-!
# The moving Lie algebra over every coefficient field

Over the complex numbers the coordinate Killing form
is that of the monodromy Lie algebra. Nondegeneracy
transfers by the nonzero integral determinant.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Arithmetic EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z) (K : Type*) [Field K] [CharZero K]

noncomputable def movingLie : LieSubalgebra K (Square K r) where
  toSubmodule := (D.E.asMatrix K).range
  lie_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨D.E.br K x y, D.moving_br_matrix x y⟩

noncomputable def movingLieEquiv : (Fin D.s → K) ≃ₗ[K] D.movingLie K :=
  LinearEquiv.ofInjective (D.E.asMatrix K) (D.E.left_asMatrix K).injective

theorem movingLieEquiv_br (x y : Fin D.s → K) :
    D.movingLieEquiv K (D.E.br K x y) = ⁅D.movingLieEquiv K x, D.movingLieEquiv K y⁆ :=
  Subtype.ext (D.moving_br_matrix x y)

theorem movingLie_complex : D.movingLie ℂ = V.monodromyLie z := by
  ext A
  change A ∈ (D.E.asMatrix ℂ).range ↔ A ∈ lie (V.algebraicMonodromy z)
  rw [D.E.mem_range_asMatrix]
  change pack A ∈ D.E.space ↔ _
  rw [D.monodromy, monodromySpace, pack_mem_lieSubspace]

theorem killing_eq (x y : Fin D.s → K) :
    D.E.killing K x y =
      killingForm K (D.movingLie K) (D.movingLieEquiv K x) (D.movingLieEquiv K y) := by
  let e := D.movingLieEquiv K
  let A := D.E.adjointMap K x * D.E.adjointMap K y
  have h : e.conj (Matrix.toLin' A) =
      (LieAlgebra.ad K (D.movingLie K) (e x)).comp (LieAlgebra.ad K (D.movingLie K) (e y)) := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := e.surjective v
    change e (A.mulVec (e.symm (e w))) = ⁅e x, ⁅e y, e w⁆⁆
    dsimp only [A]
    rw [e.symm_apply_apply, ← Matrix.mulVec_mulVec, D.E.adjoint_mulVec, D.E.adjoint_mulVec]
    simp only [e, D.movingLieEquiv_br]
  rw [killingForm_apply_apply, ← h]
  exact (Matrix.trace_toLin'_eq A).symm.trans (LinearMap.trace_conj' (Matrix.toLin' A) e).symm

theorem nondegenerate_killing : (D.E.killing K).Nondegenerate := by
  rw [D.E.killing_nondegenerate_iff K, ← D.E.killing_nondegenerate_iff ℂ]
  haveI : LieAlgebra.IsSemisimple ℂ (D.movingLie ℂ) := by
    rw [D.movingLie_complex]
    exact V.isSemisimple_monodromyLie hs z
  have h := LieAlgebra.IsKilling.killingForm_nondegenerate ℂ (D.movingLie ℂ)
  let e := D.movingLieEquiv ℂ
  have ht (x : Fin D.s → ℂ) (hx : ∀ y, D.E.killing ℂ x y = 0) : x = 0 := by
    apply e.injective
    rw [map_zero]
    apply h.1
    intro a
    obtain ⟨y, rfl⟩ := e.surjective a
    exact (D.killing_eq ℂ x y).symm.trans (hx y)
  refine ⟨ht, fun x hx => ht x fun y => ?_⟩
  rw [D.E.killing_apply, Matrix.trace_mul_comm]
  exact hx y

theorem isKilling_movingLie : LieAlgebra.IsKilling K (D.movingLie K) := by
  constructor
  rw [← LieSubmodule.toSubmodule_inj]
  refine (LieIdeal.coe_killingCompl_top K (D.movingLie K)).trans ?_
  change LinearMap.ker (killingForm K (D.movingLie K)) = ⊥
  refine bot_unique fun x hx => ?_
  obtain ⟨a, rfl⟩ := (D.movingLieEquiv K).surjective x
  have ha : a = 0 := (D.nondegenerate_killing K).1 a fun b =>
    (D.killing_eq K a b).trans (LinearMap.congr_fun hx (D.movingLieEquiv K b))
  simp [ha]

theorem isSemisimple_movingLie : LieAlgebra.IsSemisimple K (D.movingLie K) := by
  haveI := D.isKilling_movingLie K
  infer_instance

end ZilberPink.Coordinates.Variation.MonodromySplit
