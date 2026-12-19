import ZilberPink.AYMonodromy
import ZilberPink.AMExtension
import ZilberPink.AOIdeals

/-!
# Killing isometries of the moving representation

Every bracket-preserving extension acts by isometries
of the nondegenerate form. A finite-index normal subgroup
stabilizes all Lie ideals over the coefficient field.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit.AdjointExtension

open Arithmetic

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    {D : V.MonodromySplit hs z} {K Γ : Type*} [Field K] [CharZero K] [Group Γ]
    {N : Subgroup Γ} {σ : N →* Square K D.s} (A : D.AdjointExtension σ)

noncomputable def lieAction : Representation K Γ (D.movingLie K) :=
  (D.movingLieEquiv K).conjRingEquiv.toMonoidHom.comp A.action

theorem lieAction_coord (g : Γ) (x : Fin D.s → K) :
    A.lieAction g (D.movingLieEquiv K x) = D.movingLieEquiv K (A.action g x) := by
  change D.movingLieEquiv K (A.action g ((D.movingLieEquiv K).symm (D.movingLieEquiv K x))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem lieAction_bracket (g : Γ) (x y : D.movingLie K) :
    A.lieAction g ⁅x, y⁆ = ⁅A.lieAction g x, A.lieAction g y⁆ := by
  obtain ⟨u, rfl⟩ := (D.movingLieEquiv K).surjective x
  obtain ⟨v, rfl⟩ := (D.movingLieEquiv K).surjective y
  simp only [← D.movingLieEquiv_br, lieAction_coord, A.bracket]

theorem preserves_killing (g : Γ) (x y : Fin D.s → K) :
    D.E.killing K (A.action g x) (A.action g y) = D.E.killing K x y := by
  let f : D.movingLie K →ₗ⁅K⁆ D.movingLie K :=
    { toLinearMap := A.lieAction g
      map_lie' := A.lieAction_bracket g _ _ }
  let e := LieEquiv.ofBijective f (A.lieAction.apply_bijective g)
  rw [D.killing_eq, D.killing_eq, ← A.lieAction_coord, ← A.lieAction_coord]
  exact LieAlgebra.killingForm_of_equiv_apply e _ _

theorem finiteIndex_idealAction :
    (idealPermutation A.lieAction A.lieAction_bracket).ker.FiniteIndex := by
  haveI := D.isSemisimple_movingLie K
  exact finiteIndex_idealPermutation _ _

theorem isOpen_idealAction {F : Type*} [NontriviallyNormedField F] [CompleteSpace F] [CharZero F]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] {τ : N →* Square F D.s} (B : D.AdjointExtension τ)
    (hc : ∀ x, Continuous (fun g => B.action g x)) :
    IsOpen ((idealPermutation B.lieAction B.lieAction_bracket).ker : Set Γ) := by
  haveI := D.isSemisimple_movingLie F
  haveI : IsTopologicalAddGroup (D.movingLie F) :=
    inferInstanceAs (IsTopologicalAddGroup (D.movingLie F).toSubmodule)
  haveI : ContinuousSMul F (D.movingLie F) :=
    inferInstanceAs (ContinuousSMul F (D.movingLie F).toSubmodule)
  apply isOpen_idealPermutation
  · intro x
    obtain ⟨u, rfl⟩ := (D.movingLieEquiv F).surjective x
    simp only [B.lieAction_coord]
    exact (D.movingLieEquiv F).toLinearMap.continuous_of_finiteDimensional.comp (hc u)
  · exact fun I => I.toSubmodule.closed_of_finiteDimensional

end ZilberPink.Coordinates.Variation.MonodromySplit.AdjointExtension
