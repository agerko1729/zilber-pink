import ZilberPink.YRFlatIdeal
import ZilberPink.YRFrozenLie

/-!
# The ideal invisible to the filtration has type (0,0)

The Hodge grading on the moving system is inner. Its action
on an ideal of filtration-preserving adjoint operators is
strictly triangular, hence Killing-orthogonal to the ideal.
Nondegeneracy on every ideal forces this action to vanish.
-/

namespace ZilberPink.Coordinates

open Matrix
noncomputable section

variable {r : ℕ} {a : Fin r → ℤ} {A T B : Mat r}

theorem GradeProjection.trace_mul_bracket (w : ℤ) (hB : B.det ≠ 0)
    (hA : A ∈ parabolic a B) (hT : T ∈ parabolic a B) :
    (A * bracket (grade w a B) T).trace = 0 := by
  let C := bracket (grade w a B) T
  have hu := isUnit_iff_ne_zero.mpr hB
  have he : (sandwich B⁻¹ B A * sandwich B⁻¹ B C).trace = (A * C).trace := by
    change (B⁻¹ * A * B * (B⁻¹ * C * B)).trace = _
    simp only [mul_assoc,B.mul_nonsing_inv_cancel_left _ hu]
    rw [trace_mul_comm, mul_assoc, mul_assoc, B.mul_nonsing_inv hu, mul_one]
  rw [← he]
  rw [← endFiltration_zero,mem_endFiltration_iff hB] at hA hT
  apply Finset.sum_eq_zero
  intro i _
  change ∑ j, sandwich B⁻¹ B A i j * sandwich B⁻¹ B (bracket (grade w a B) T) j i = 0
  apply Finset.sum_eq_zero
  intro j _
  rw [bracket_coord w a hB]
  rcases lt_trichotomy (a i) (a j) with h | h | h
  · rw [hA i j (by omega),zero_mul]
  · rw [h,sub_self,mul_zero,Int.cast_zero,zero_mul,mul_zero]
  rw [hT j i (by omega),mul_zero,mul_zero]

theorem piece_zero_of_grade {v : Vec r} (hB : B.det ≠ 0) (h : (grade 0 a B).mulVec v = 0) :
    v ∈ piece a B 0 := by
  have hu := isUnit_iff_ne_zero.mpr hB
  refine ⟨B⁻¹.mulVec v,?_,by rw [mulVec_mulVec,B.mul_nonsing_inv hu,one_mulVec]⟩
  intro i hi
  change a i ≠ 0 at hi
  have hn : ((2*a i-0:ℤ):ℂ) ≠ 0 := by exact_mod_cast (show 2*a i-0 ≠ 0 by omega)
  have he := congrArg B⁻¹.mulVec h
  simp only [mulVec_mulVec,grade,← mul_assoc,B.nonsing_inv_mul hu,one_mul,mulVec_zero] at he
  rw [← mulVec_mulVec] at he
  have hf := congrFun he i
  rw [mulVec_diagonal,Pi.zero_apply] at hf
  exact (mul_eq_zero.mp hf).resolve_left hn

namespace Variation.MonodromySplit

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z)

theorem grade_inner :
    ∃ v, D.E.adjointMap ℂ v = grade 0 D.moving.variation.label (D.moving.variation.H z z) := by
  let W := D.moving.variation
  have hB := (W.polarized z z (W.covers z)).basis
  have hg := lieSpace_mono (rational_pointGroup _ _ _ hB) (W.rational_genericGroup hs z)
    (pointGroup_le _ _ _ (W.rational_genericGroup hs z) (W.torus_subset_genericGroup z))
    (grade_mem_lie _ _ _ hB)
  change grade 0 W.label (W.H z z) ∈ (D.E.adjointMap ℂ).range
  rw [D.adjointMap_range,D.fullLie]
  exact hg

theorem ideal_piece_zero (J : LieIdeal ℂ (D.movingLie ℂ))
    (hJ : ∀ x, D.movingLieEquiv ℂ x ∈ J → D.E.adjointMap ℂ x ∈
      parabolic D.moving.variation.label (D.moving.variation.H z z))
    {x : Vec D.s} (hx : D.movingLieEquiv ℂ x ∈ J) :
    x ∈ piece D.moving.variation.label (D.moving.variation.H z z) 0 := by
  haveI := D.isKilling_movingLie ℂ
  let W := D.moving.variation
  have hB := (W.polarized z z (W.covers z)).basis
  obtain ⟨v,hv⟩ := D.grade_inner
  have hm : D.movingLieEquiv ℂ (D.E.br ℂ v x) ∈ J := by
    rw [D.movingLieEquiv_br]
    exact J.lie_mem hx
  have ho : D.movingLieEquiv ℂ (D.E.br ℂ v x) ∈ J.killingCompl := by
    rw [LieIdeal.mem_killingCompl]
    intro y hy
    obtain ⟨u,rfl⟩ := (D.movingLieEquiv ℂ).surjective y
    rw [← D.killing_eq,D.E.killing_apply,D.E.adjoint_br ℂ D.moving_br_matrix,hv]
    exact GradeProjection.trace_mul_bracket 0 hB (hJ u hy) (hJ x hx)
  have he : D.movingLieEquiv ℂ (D.E.br ℂ v x) ∈ J ⊓ J.killingCompl := ⟨hm,ho⟩
  rw [J.isCompl_killingCompl.inf_eq_bot,LieSubmodule.mem_bot] at he
  apply piece_zero_of_grade hB
  rw [← hv,D.E.adjoint_mulVec]
  exact (D.movingLieEquiv ℂ).injective (he.trans (map_zero _).symm)

theorem flatIdeal_piece_zero {x : Vec D.s} (hx : D.movingLieEquiv ℂ x ∈ D.flatIdeal) :
    x ∈ piece D.moving.variation.label (D.moving.variation.H z z) 0 := by
  refine D.ideal_piece_zero D.flatIdeal ?_ hx
  intro u hu
  have h : M.Near z (fun y => D.E.adjointMap ℂ u ∈ parabolic D.moving.variation.label (D.moving.variation.H z y)) :=
    (D.mem_flatIdeal_iff u).mp hu
  exact h.self

end Variation.MonodromySplit
end
end ZilberPink.Coordinates
