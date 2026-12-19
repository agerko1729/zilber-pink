import ZilberPink.SplitCharactersLattice

/-!
# An integral representation extending a primitive sublattice

The integral splitting is a splitting of abelian groups.
Only the injection is asserted to commute with the kernel action.
-/

namespace ZilberPink.Trace.SplitExact

open Set Function Arithmetic
noncomputable section

variable {N E B : Type} [Group N] [Group E] [Group B]
    {i : N →* E} {p : E →* B} {s : B →* E} (D : SplitExact i p s)
    {r : ℕ} (σ : N →* Square ℤ r)

private def asMatrix {M : Type} [AddCommGroup M] {k : ℕ}
    (e : M ≃ₗ[ℤ] (Fin k → ℤ)) (T : E →* Module.End ℤ M) : E →* Square ℤ k where
  toFun g := LinearMap.toMatrix' (e.toLinearMap.comp ((T g).comp e.symm.toLinearMap))
  map_one' := Matrix.ext_iff_mulVec.mpr fun v => by
    rw [LinearMap.toMatrix'_mulVec,Matrix.one_mulVec,map_one]
    exact e.apply_symm_apply _
  map_mul' g h := Matrix.ext_iff_mulVec.mpr fun v => by
    rw [← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,map_mul]
    change e (T g (T h (e.symm v))) = e (T g (e.symm (e (T h (e.symm v)))))
    rw [e.symm_apply_apply]

private theorem asMatrix_apply {M : Type} [AddCommGroup M] {k : ℕ}
    (e : M ≃ₗ[ℤ] (Fin k → ℤ)) (T : E →* Module.End ℤ M) (g : E) (v : M) :
    (asMatrix e T g).mulVec (e v) = e (T g v) := by
  change (LinearMap.toMatrix' _).mulVec _ = _
  rw [LinearMap.toMatrix'_mulVec]
  change e (T g (e.symm (e v))) = _
  rw [e.symm_apply_apply]

theorem exists_primitive_inclusion (V : N →* Square ℂ r)
    (he : ∀ n, (σ n).map (Int.castRingHom ℂ) = V n)
    (hs : TraceSeparates V) (h : (traceOrbit D.conjugation (matrixTrace V)).Finite) :
    ∃ (k : ℕ) (ρ : E →* Square ℤ k) (X : Matrix (Fin k) (Fin r) ℤ) (P : Matrix (Fin r) (Fin k) ℤ),
      P * X = 1 ∧ ∀ n, ρ (i n) * X = X * σ n := by
  let M := D.coefficientModule σ
  letI : Module.Finite ℤ M := D.finite_coefficientModule σ V he hs h
  letI : Module.Free ℤ M := Module.free_of_finite_type_torsion_free'
  let e := (Module.finBasis ℤ M).equivFun
  let T := D.coefficientAction σ
  let X := LinearMap.toMatrix' (e.toLinearMap.comp (D.coefficientIncl σ))
  let P := LinearMap.toMatrix' ((D.coefficientRetract σ).comp e.symm.toLinearMap)
  have hX (v : Fin r → ℤ) : X.mulVec v = e (D.coefficientIncl σ v) := LinearMap.toMatrix'_mulVec _ _
  have hP (v : M) : P.mulVec (e v) = D.coefficientRetract σ v := by
    rw [show P = LinearMap.toMatrix' _ from rfl,LinearMap.toMatrix'_mulVec]
    change D.coefficientRetract σ (e.symm (e v)) = _
    rw [e.symm_apply_apply]
  refine ⟨_,asMatrix e T,X,P,Matrix.ext_iff_mulVec.mpr fun v => ?_,fun n => Matrix.ext_iff_mulVec.mpr fun v => ?_⟩
  · rw [← Matrix.mulVec_mulVec,hX,hP,D.coefficient_retract,Matrix.one_mulVec]
  · rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hX,hX,asMatrix_apply]
    exact congrArg e (D.coefficient_intertwines σ n v)

end
end ZilberPink.Trace.SplitExact
