import ZilberPink.GaugeRigidityGalois

/-!
# The simple ideals of the moving algebra in Killing coordinates
-/

namespace ZilberPink.Fuchsian.FrickeIdeal

open Coordinates Matrix Module Set
noncomputable section

theorem killing_disjoint {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {I J : LieIdeal ℂ L} (h : Disjoint I J) {v w : L} (hv : v ∈ I) (hw : w ∈ J) :
    killingForm ℂ L v w = 0 := by
  have hz : (LieAlgebra.ad ℂ L v).comp (LieAlgebra.ad ℂ L w) = 0 := by
    refine LinearMap.ext fun x => ?_
    change ⁅v, ⁅w, x⁆⁆ = 0
    have hm : ⁅v, ⁅w, x⁆⁆ ∈ I ⊓ J :=
      ⟨lie_mem_left ℂ L I v _ hv, J.lie_mem (lie_mem_left ℂ L J w x hw)⟩
    rw [h.eq_bot] at hm
    exact (LieSubmodule.mem_bot _).mp hm
  rw [killingForm_apply_apply,hz,map_zero]

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {m r : ℕ} {M : ProjectiveModel X m}
  {V : Variation M r} {hs : M.Smooth} {x : X} (D : V.MonodromySplit hs x)

theorem ideal_decomposition : ∃ (n : ℕ) (J : Fin n → LieIdeal ℂ (D.movingLie ℂ)),
    (∀ i, IsAtom (J i)) ∧ (⨆ i, D.idealCoordinates (J i)) = ⊤ ∧
    ∀ i j, i ≠ j → ∀ v ∈ D.idealCoordinates (J i), ∀ w ∈ D.idealCoordinates (J j), D.E.killing ℂ v w = 0 := by
  classical
  letI := D.isSemisimple_movingLie ℂ
  letI : Finite (LieIdeal ℂ (D.movingLie ℂ)) := Arithmetic.finite_lie_ideals
  let I := {J : LieIdeal ℂ (D.movingLie ℂ) // IsAtom J}
  letI := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  let J := fun i => (e i).val
  have hj (i) : IsAtom (J i) := (e i).property
  have ht : ⨆ i, J i = ⊤ := by
    rw [eq_top_iff,← LieAlgebra.IsSemisimple.sSup_atoms_eq_top]
    refine sSup_le fun K hK => ?_
    obtain ⟨i,hi⟩ := e.surjective ⟨K,hK⟩
    exact le_iSup_of_le i (congrArg Subtype.val hi).ge
  refine ⟨Fintype.card I,J,hj,?_,?_⟩
  · let f := D.movingLieEquiv ℂ
    have hu : ⨆ i, (J i).toSubmodule = ⊤ := LieSubmodule.iSup_toSubmodule_eq_top.mpr ht
    have h (i) : D.idealCoordinates (J i) = (J i).toSubmodule.map f.symm.toLinearMap :=
      Submodule.comap_equiv_eq_map_symm _ _
    simp_rw [h]
    rw [← Submodule.map_iSup,hu,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr f.symm.surjective
  intro i j h v hv w hw
  have hd := (hj i).disjoint_of_ne (hj j) ((Subtype.val_injective.comp e.injective).ne h)
  rw [D.killing_eq]
  exact killing_disjoint hd hv hw

end
end ZilberPink.Fuchsian.FrickeIdeal
