import ZilberPink.AdjointTraceAction
import ZilberPink.AZBracketGroup
import ZilberPink.YRFrozenLie
import Mathlib.Tactic.NoncommRing

/-!
# Lifting an inner Lie derivation to conjugation by an exponential
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open NormedSpace
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z)

theorem acts_exp (v : Vec D.s) :
    D.E.Acts (exp (D.E.asMatrix ℂ v)) (exp (D.E.adjointMap ℂ v)) := by
  intro w
  let A := D.E.asMatrix ℂ v
  let P := D.E.adjointMap ℂ v
  let L : Mat D.s →ₗ[ℂ] Mat r :=
    { toFun := fun T => D.E.asMatrix ℂ (T.mulVec w)
      map_add' := by intro _ _; rw [Matrix.add_mulVec,map_add]
      map_smul' := by intro _ _; rw [Matrix.smul_mulVec,map_smul]; rfl }
  let B := fun t : ℂ => L (exp (t • P))
  have hb (t : ℂ) : HasDerivAt B (A * B t - B t * A) t := by
    have h : L (P * exp (t • P)) = A * B t - B t * A := by
      change D.E.asMatrix ℂ ((D.E.adjointMap ℂ v * exp (t • P)).mulVec w) = _
      rw [← Matrix.mulVec_mulVec,D.E.adjoint_mulVec,D.moving_br_matrix]
      rfl
    rw [← h]
    exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' P t)
  let f := fun t : ℂ => exp (t • (-A)) * B t * exp (t • A)
  have hf (t : ℂ) : HasDerivAt f 0 t := by
    have h := ((hasDerivAt_exp_smul_const (-A) t).fun_mul (hb t)).fun_mul (hasDerivAt_exp_smul_const' A t)
    have he : (exp (t • (-A)) * (-A) * B t + exp (t • (-A)) * (A * B t - B t * A)) * exp (t • A) +
        exp (t • (-A)) * B t * (A * exp (t • A)) = 0 := by noncomm_ring
    rw [← he]
    exact h
  have he := is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv) 1 0
  simp only [f,B,one_smul,zero_smul,exp_zero,one_mul,mul_one] at he
  change exp A * D.E.asMatrix ℂ w = L (exp P) * exp A
  have h₁ : L 1 = D.E.asMatrix ℂ w := by change D.E.asMatrix ℂ ((1 : Mat D.s).mulVec w) = _; rw [Matrix.one_mulVec]
  rw [← h₁,← he,← mul_assoc,← mul_assoc,← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right,
    add_neg_cancel,exp_zero,one_mul]

theorem exists_exp_lift {T : Mat D.s} (ht : T ∈ lie D.E.bracketGroup) :
    ∃ A ∈ V.algebraicMonodromy z, D.E.Acts A (exp T) := by
  have hm : T ∈ (D.E.adjointMap ℂ).range := by
    rw [D.adjointMap_range]
    exact D.lie_bracketGroup_le ht
  obtain ⟨v,rfl⟩ := hm
  refine ⟨_,(V.rational_algebraicMonodromy z).exp_mem ?_,D.acts_exp v⟩
  change D.E.asMatrix ℂ v ∈ V.monodromyLie z
  rw [← D.movingLie_complex]
  exact ⟨v,rfl⟩

end
end ZilberPink.Coordinates.Variation.MonodromySplit
