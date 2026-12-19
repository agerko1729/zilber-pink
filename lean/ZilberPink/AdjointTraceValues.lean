import ZilberPink.AdjointTraceKernel
import ZilberPink.AdjointTraceExponential

/-!
# Finitely many traces over an adjoint conjugacy class
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Set NormedSpace
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z)

def traceFiber (T P : Mat D.s) : Set ℂ :=
  {x | ∃ A ∈ V.algebraicMonodromy z, ∃ Q : Mat D.s,
    Q.det ≠ 0 ∧ P*Q = T*P ∧ D.E.Acts A Q ∧ A.trace = x}

theorem finite_traceFiber (T : Mat D.s) {P : Mat D.s} (hP : P.det ≠ 0) :
    (D.traceFiber T P).Finite := by
  rcases (D.traceFiber T P).eq_empty_or_nonempty with he | ⟨_,_,_,Q,hQ,hq,_⟩
  · rw [he]; exact finite_empty
  refine ((D.finite_acts_fiber Q hQ).image Matrix.trace).subset ?_
  rintro _ ⟨A,hA,R,_,hr,h,rfl⟩
  have he : R = Q := by
    have ha := congrArg (P⁻¹ * ·) (hr.trans hq.symm)
    simpa only [← mul_assoc,P.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hP),one_mul] using ha
  exact ⟨A,⟨hA,he ▸ h⟩,rfl⟩

private theorem traceFiber_shift (T P : Mat D.s) {A : Mat r} {Q : Mat D.s}
    (ha : A ∈ V.algebraicMonodromy z) (hq : Q ∈ D.E.bracketGroup) (h : D.E.Acts A Q) :
    D.traceFiber T P ⊆ D.traceFiber T (P*Q) := by
  have hG := V.rational_algebraicMonodromy z
  obtain ⟨B,hb,hab,hba⟩ := hG.inverse_mem _ ha
  obtain ⟨R,hr,hqr,_⟩ := D.E.rational_bracketGroup.inverse_mem _ hq
  rintro _ ⟨C,hc,S,hs',he,hh,rfl⟩
  refine ⟨B*C*A,hG.mul_mem _ (hG.mul_mem _ hb _ hc) _ ha,R*S*Q,?_,?_,
    ((h.inverse hab hba hqr).mul hh).mul h,?_⟩
  · rw [Matrix.det_mul,Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero hr.1 hs') hq.1
  · rw [← mul_assoc,← mul_assoc,mul_assoc P Q R,hqr,mul_one,he,mul_assoc]
  rw [Matrix.trace_mul_comm,← mul_assoc,hab,one_mul]

theorem traceFiber_mul (T P : Mat D.s) {A : Mat r} {Q : Mat D.s}
    (ha : A ∈ V.algebraicMonodromy z) (hq : Q ∈ D.E.bracketGroup) (h : D.E.Acts A Q) :
    D.traceFiber T (P*Q) = D.traceFiber T P := by
  refine Subset.antisymm ?_ (D.traceFiber_shift T P ha hq h)
  obtain ⟨B,hb,hab,hba⟩ := (V.rational_algebraicMonodromy z).inverse_mem _ ha
  obtain ⟨R,hr,hqr,_⟩ := D.E.rational_bracketGroup.inverse_mem _ hq
  simpa only [mul_assoc,hqr,mul_one] using D.traceFiber_shift T (P*Q) hb hr (h.inverse hab hba hqr)

theorem finite_adjoint_values (T : Mat D.s) : (⋃₀ (D.traceFiber T '' D.E.bracketGroup)).Finite := by
  have hG := D.E.rational_bracketGroup
  have hf : (D.traceFiber T '' D.E.bracketGroup).Finite := by
    apply hG.finite_image_of_exp
    intro P _ Y hY
    obtain ⟨A,ha,he⟩ := D.exists_exp_lift hY
    exact D.traceFiber_mul T P ha (hG.exp_mem hY) he
  refine hf.sUnion ?_
  rintro _ ⟨P,hP,rfl⟩
  exact D.finite_traceFiber T hP.1

end
end ZilberPink.Coordinates.Variation.MonodromySplit
