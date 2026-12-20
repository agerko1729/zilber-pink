import ZilberPink.SpinDimensionIdeals

/-! Rational Lie isomorphisms preserve the dimensions and fields of definition of the simple ideals. -/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Matrix Module Coordinates Set Function
noncomputable section

variable {A B : ModelObj} {r s : ℕ} {V : Variation A.M r} {W : Variation B.M s} {x : A.X} {y : B.X}
    {D : V.MonodromySplit A.smooth x} {E : W.MonodromySplit B.smooth y}

private def pullIdeals {L L' : Type} [LieRing L] [LieAlgebra ℂ L] [LieRing L'] [LieAlgebra ℂ L']
    (e : L ≃ₗ⁅ℂ⁆ L') : LieIdeal ℂ L' ≃o LieIdeal ℂ L where
  toFun I := I.comap e.toLieHom
  invFun I := I.comap e.symm.toLieHom
  left_inv I := by
    ext u
    change e (e.symm u) ∈ I ↔ u ∈ I
    rw [e.apply_symm_apply]
  right_inv I := by
    ext u
    change e.symm (e u) ∈ I ↔ u ∈ I
    rw [e.symm_apply_apply]
  map_rel_iff' := by
    intro I J
    constructor
    · intro h u hu
      obtain ⟨v,rfl⟩ := e.toLinearEquiv.surjective u
      exact h (show v ∈ I.comap e.toLieHom from hu)
    exact fun h _ hv => h hv

abbrev coordMap (e : D.movingLie ℂ ≃ₗ⁅ℂ⁆ E.movingLie ℂ) : Vec D.s ≃ₗ[ℂ] Vec E.s :=
  (D.movingLieEquiv ℂ).trans (e.toLinearEquiv.trans (E.movingLieEquiv ℂ).symm)

theorem coordMap_eq (e : D.movingLie ℂ ≃ₗ⁅ℂ⁆ E.movingLie ℂ) (v : Vec D.s) :
    E.movingLieEquiv ℂ (coordMap e v) = e (D.movingLieEquiv ℂ v) :=
  (E.movingLieEquiv ℂ).apply_symm_apply _

theorem TernaryIdeals.of_equiv (h : TernaryIdeals D) (e : D.movingLie ℂ ≃ₗ⁅ℂ⁆ E.movingLie ℂ)
    (hr : ∀ (σ : ℂ ≃+* ℂ) v, coordMap e (σ ∘ v) = σ ∘ coordMap e v) : TernaryIdeals E := by
  intro J hJ
  let I := pullIdeals e J
  obtain ⟨hd,hq⟩ := h I (((pullIdeals e).isAtom_iff J).mpr hJ)
  let f := coordMap e
  have he (v) : f v ∈ E.idealCoordinates J ↔ v ∈ D.idealCoordinates I := by
    change E.movingLieEquiv ℂ (coordMap e v) ∈ J ↔ e (D.movingLieEquiv ℂ v) ∈ J
    rw [coordMap_eq]
  have hm : E.idealCoordinates J = (D.idealCoordinates I).map f.toLinearMap := by
    apply le_antisymm
    · intro u hu
      obtain ⟨v,rfl⟩ := f.surjective u
      exact ⟨v,(he v).mp hu,rfl⟩
    rintro _ ⟨v,hv,rfl⟩
    exact (he v).mpr hv
  constructor
  · rw [hm,f.finrank_map_eq,hd]
  intro σ u hu
  obtain ⟨v,rfl⟩ := f.surjective u
  rw [←hr σ v]
  exact (he _).mpr (hq σ v ((he v).mp hu))

end
end ZilberPink.Fuchsian.SpinSquare.Dimension
