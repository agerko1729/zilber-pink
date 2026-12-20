import ZilberPink.HodgeResidueNaturality

/-! Compatibility and choice independence of logarithms with normalized residue. -/

namespace ZilberPink.Coordinates.HodgeMinors.Residue

open Matrix NormedSpace
open scoped Matrix.Norms.Frobenius

variable {d r : ℕ} {T : Mat d} {U : Mat r} {A : Matrix (Fin d) (Fin r) ℂ}
    (D : Data T) (E : Data U)

private theorem derivative (L : Mat d) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : Mat d →ₗ[ℂ] E) : HasDerivAt (fun z => F (phase L z)) (F L) 0 := by
  have h : HasDerivAt (phase L) L 0 := by
    simpa only [phase,zero_smul,exp_zero,one_mul] using hasDerivAt_exp_smul_const L (0:ℂ)
  exact F.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ h

theorem Data.intertwine (h : T * A = A * U) : D.L * A = A * E.L := by
  let F : Mat d →ₗ[ℂ] Matrix (Fin d) (Fin r) ℂ :=
    { toFun := fun X => X * A, map_add' := fun _ _ => Matrix.add_mul ..,
      map_smul' := fun _ _ => Matrix.smul_mul .. }
  let G : Mat r →ₗ[ℂ] Matrix (Fin d) (Fin r) ℂ :=
    { toFun := fun X => A * X, map_add' := fun _ _ => Matrix.mul_add ..,
      map_smul' := fun _ _ => Matrix.mul_smul .. }
  have hf := derivative D.L F
  have he : (fun z => F (phase D.L z)) = fun z => G (phase E.L z) :=
    funext (D.intertwine_phase E h)
  rw [he] at hf
  exact hf.unique (derivative E.L G)

theorem Data.L_eq (E : Data T) : D.L = E.L := by
  simpa only [mul_one,one_mul] using D.intertwine E (A := 1) (by simp)

end ZilberPink.Coordinates.HodgeMinors.Residue
