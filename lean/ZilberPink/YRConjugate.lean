import ZilberPink.ATMonodromy
import ZilberPink.ENFiltration

/-!
# Lie algebras and flags under a complex identification

An identification carrying one group of loop matrices
onto another carries their monodromy Lie algebras
onto one another, even without a rational marking.
-/

namespace ZilberPink.Coordinates

open Set Arithmetic

variable {r s : ℕ} (e : Vec r ≃ₗ[ℂ] Vec s)

noncomputable def frameConj : Mat r ≃ₐ[ℂ] Mat s :=
  Matrix.toLinAlgEquiv'.trans ((e.conjAlgEquiv ℂ).trans Matrix.toLinAlgEquiv'.symm)

theorem frameConj_mulVec (T : Mat r) (v : Vec r) :
    (frameConj e T).mulVec (e v) = e (T.mulVec v) := by
  change (LinearMap.toMatrix' ((e.conjAlgEquiv ℂ) (Matrix.toLin' T))).mulVec (e v) = _
  rw [LinearMap.toMatrix'_mulVec]
  change e (T.mulVec (e.symm (e v))) = _
  rw [e.symm_apply_apply]

theorem frameConj_endFiltration {a : Fin r → ℤ} {b : Fin s → ℤ} {B : Mat r} {C : Mat s}
    (he : ∀ p v, e v ∈ step b C p ↔ v ∈ step a B p) (p : ℤ) (T : Mat r) :
    frameConj e T ∈ endFiltration b C p ↔ T ∈ endFiltration a B p := by
  constructor
  · intro h q v hv
    apply (he _ _).mp
    rw [← frameConj_mulVec]
    exact h q ((he _ _).mpr hv)
  intro h q w hw
  obtain ⟨v,rfl⟩ := e.surjective w
  rw [frameConj_mulVec, he]
  exact h q ((he _ _).mp hw)

private theorem tangent_algEquiv (f : Mat r ≃ₐ[ℂ] Mat s) {S : Set (Mat r)} {T : Set (Mat s)}
    (h : MapsTo f S T) {A : Mat r} (ha : Tangent ℂ S A) : Tangent ℂ T (f A) := by
  intro d v p hp
  have he : Vanishes S (fun i => (v i).comp f.toLinearEquiv.toLinearMap) p :=
    fun _ hx => hp _ (h hx)
  have ht := ha d _ p he
  change ∑ i, MvPolynomial.eval (fun j => v j (f 1)) (MvPolynomial.pderiv i p) * v i (f A) = 0 at ht
  rwa [map_one] at ht

theorem map_lie_matrixClosure (f : Mat r ≃ₐ[ℂ] Mat s) {Δ : Subgroup (RationalChange r)}
    {Λ : Subgroup (RationalChange s)}
    (h : f '' (RationalChange.l '' (Δ : Set (RationalChange r))) =
      RationalChange.l '' (Λ : Set (RationalChange s))) :
    (lieSpace (rational_matrixClosure Δ)).map f.toLinearEquiv.toLinearMap =
      lieSpace (rational_matrixClosure Λ) := by
  refine le_antisymm ?_ fun T ht => ?_
  · rintro _ ⟨A,ha,rfl⟩
    apply (tangent_iff_lie_matrixClosure Λ _).mp
    refine tangent_algEquiv f ?_ ((tangent_iff_lie_matrixClosure Δ _).mpr ha)
    exact mapsTo_iff_image_subset.mpr h.subset
  refine ⟨f.symm T, ?_, f.apply_symm_apply T⟩
  apply (tangent_iff_lie_matrixClosure Δ _).mp
  refine tangent_algEquiv f.symm ?_ ((tangent_iff_lie_matrixClosure Λ _).mpr ht)
  rw [← h]
  rintro _ ⟨x,hx,rfl⟩
  rwa [f.symm_apply_apply]

end ZilberPink.Coordinates
