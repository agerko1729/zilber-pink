import ZilberPink.BKUFieldCandidate
import ZilberPink.GradingProjectorTrace

/-!
# Normalizing a transported Lie projector by its trace

A change of frame conjugates the projector on the endomorphism
space. For nonzero image, the trace divided by the dimension of
that image is a constant rational row with value one.
-/

namespace ZilberPink.Coordinates.FieldProjector

open Filter Matrix EndHodge GradingProjector
open scoped Topology
noncomputable section

variable {B : ModelObj} {r s : ℕ} {V : Variation B.M r} {x : B.X}
    {hb : B.M.StableOverAlgebraics} {L : B.M.ImmersedPlot (whole B.X) x s}

private theorem trace_action {A : Mat r} (hA : A.det ≠ 0) (X : Mat r) :
    pack (1 : Mat r) ⬝ᵥ (action A).mulVec (pack X) = X.trace := by
  have he : (action A).mulVec (pack X) = pack (A*X*A⁻¹) := by
    apply (unpackEquiv r).injective
    change unpack ((action A).mulVec (pack X)) = unpack (pack (A*X*A⁻¹))
    rw [action,unpack_mulVec,unpack_pack,unpack_pack]
  rw [he,dotProduct_comm,←transpose_one (n:=Fin r) (α:=ℂ),pack_trace,mul_one,
    trace_mul_comm,←mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA),one_mul]

theorem Candidate.trace_normalization (T : Candidate (B:=B) V x)
    (D : V.ArithmeticPatch L) (P : ProjectiveModel.FieldProjection hb L) :
    T.u = 0 ∨ ∃ b : Vec P.d → Vec ((r*r)*(r*r)), CovariantRow.Regular P.C b ∧
      ∀ᶠ t in 𝓝 0, CovariantRow.Equation.pair b (D.projectorPatch.transported P T.u) t = 1 := by
  let m := Module.finrank ℂ (subspace T.R)
  by_cases hm : m = 0
  · left
    have hs : subspace T.R = ⊥ := Submodule.finrank_eq_zero.mp hm
    have he : T.projection.val = 0 := by
      apply Matrix.ext_iff_mulVec.mpr
      intro v
      rw [zero_mulVec]
      exact hs.le (T.projection.lands v)
    rw [Candidate.u,he]
    rfl
  right
  let b : Vec P.d → Vec ((r*r)*(r*r)) := fun _ => (m:ℂ)⁻¹ • pack (1 : Mat (r*r))
  refine ⟨b,?_,?_⟩
  · intro i
    obtain ⟨j,k,rfl⟩ := exists_index i
    simp only [b,Pi.smul_apply,smul_eq_mul,pack_index]
    by_cases hj : j = k
    · subst k
      simpa using RegularOverAlgebraics.polynomial (z:=P.C.g)
        (MvPolynomial.C ((m : algebraicClosure ℚ ℂ)⁻¹))
    simpa [hj] using RegularOverAlgebraics.polynomial (z:=P.C.g) 0
  have hi := (analytic_det_frame D.remark.analytic).continuousAt.eventually_ne D.remark.invertible
  filter_upwards [P.tendsto.eventually hi] with t ht
  let A := action (D.remark.c (P.f t))
  have hA : A.det ≠ 0 := action_det_ne ht
  change ((m:ℂ)⁻¹ • pack (1 : Mat (r*r))) ⬝ᵥ (action A).mulVec (pack T.projection.val) = 1
  rw [smul_dotProduct,trace_action hA,T.projection.trace,smul_eq_mul]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm)

end
end ZilberPink.Coordinates.FieldProjector
