import ZilberPink.BKUFieldPositiveMoving
import ZilberPink.BKUFieldPositiveRegular
import ZilberPink.SpinProductMoving
import ZilberPink.TransportAdjointConjugate

/-!
# Rational changes of coordinates and finite index

A weight-zero system on the algebraically punctured line inherits
the matching result when its monodromy is commensurable, up to
rational conjugation, with that of a moving adjoint with rational
ternary simple ideals. The adjoint can live on a different base.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Coordinates AffineLine Set
noncomputable section

private theorem conjugate_lie {r : ℕ} (T : RationalChange r) (Γ : Subgroup (RationalChange r)) :
    MapsTo T.act (lie (matrixClosure Γ)) (lie (matrixClosure (T.conjugateGroup Γ))) := by
  apply T.maps_lie
  change matrixClosure Γ ⊆ T.act ⁻¹' matrixClosure (T.conjugateGroup Γ)
  apply matrixClosure_le _ (T.rational_preimage (rational_matrixClosure _))
  exact fun g hg => mem_matrixClosure _ ((T.conj_mem_conjugateGroup Γ g).mpr hg)

variable {A : ModelObj} {r d : ℕ} {V : Variation A.M r} {z : A.X}
    {E : V.MonodromySplit A.smooth z} (hE : TernaryIdeals E)
    {F : Finset ℂ} (hp : ∀ t ∈ F, IsAlgebraic ℚ t)
    {W : Variation (model F) E.s} {b x : Space F}

include hE in
theorem TernaryIdeals.matching_of_conjugate_adjoint (hw : W.weight = 0) (T : RationalChange E.s)
    (hi : MapsTo T.act (lie (E.moving.variation.algebraicMonodromy z)) (lie (W.algebraicMonodromy b)))
    (hj : MapsTo T.reverse.act (lie (W.algebraicMonodromy b)) (lie (E.moving.variation.algebraicMonodromy z)))
    (hx : ¬ IsAlgebraic ℚ (coord x)) (L : (model F).ImmersedPlot (whole (Space F)) x d) :
    ∃ D : W.ArithmeticPatch L, D.i = x ∧
      ∀ P : ProjectiveModel.FieldProjection (stable_of_algebraic hp) L,
        (D.projectorPatch (B:=ClosedFamily.plane F)).AllConjugatesMatch P (W.gradingVector x) := by
  have hfull := E.fullMonodromyLie_of_conjugate_adjoint (smooth F) b hw T.det_left_ne_zero (fun y => by
    rw [Matrix.inv_eq_right_inv T.lv]
    exact hi (E.adjointMap_mem_monodromyLie y))
  obtain ⟨H⟩ := E.moving.variation.exists_monodromySplit_smooth A.smooth z
  obtain ⟨J⟩ := W.exists_monodromySplit_smooth (smooth F) b
  have ht := SpinProduct.moving_ternary H hE
  have hj' := ht.of_conjugate (B:=ClosedFamily.plane F) (E:=J) T hi hj
  exact Permuted.exists_patch_matching_full J hp hj' hx L hw hfull

include hE in
theorem TernaryIdeals.matching_of_commensurable (hw : W.weight = 0) (T : RationalChange E.s)
    (hi : (W.monodromyGroup b).relIndex (T.conjugateGroup (E.moving.variation.monodromyGroup z)) ≠ 0)
    (hj : (T.conjugateGroup (E.moving.variation.monodromyGroup z)).relIndex (W.monodromyGroup b) ≠ 0)
    (hx : ¬ IsAlgebraic ℚ (coord x)) (L : (model F).ImmersedPlot (whole (Space F)) x d) :
    ∃ D : W.ArithmeticPatch L, D.i = x ∧
      ∀ P : ProjectiveModel.FieldProjection (stable_of_algebraic hp) L,
        (D.projectorPatch (B:=ClosedFamily.plane F)).AllConjugatesMatch P (W.gradingVector x) := by
  let Γ := E.moving.variation.monodromyGroup z
  let Δ := W.monodromyGroup b
  have h₁ := lie_matrixClosure_subset (rational_matrixClosure Δ) hi (fun _ h => mem_matrixClosure _ h.1)
  have h₂ := lie_matrixClosure_subset (rational_matrixClosure (T.conjugateGroup Γ)) hj
    (fun _ h => mem_matrixClosure _ h.1)
  refine hE.matching_of_conjugate_adjoint hp hw T (b:=b) (fun _ h => h₁ (conjugate_lie T Γ h)) ?_ hx L
  have h := conjugate_lie T⁻¹ (T.conjugateGroup Γ)
  rw [T.inv_conjugateGroup] at h
  exact fun _ ht => h (h₂ ht)

end
end ZilberPink.Fuchsian.SpinSquare.Dimension
