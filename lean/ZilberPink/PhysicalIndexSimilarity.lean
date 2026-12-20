import ZilberPink.PhysicalIndexChains

/-!
# Conjugation preserves the similarity type of normalized residues

This treats eigenvalues with arbitrary nontrivial
nilpotent parts. No semisimplicity of the local
residue is required.
-/

namespace ZilberPink.Fuchsian.Physical

open Matrix Module Coordinates LogDegree
noncomputable section

variable {r : ℕ} {A : Mat r}

theorem basis_of_rationalAction (h : rationalAction A.mulVecLin) :
    ∃ B : Mat r, B.det ≠ 0 ∧ ∀ i j, ∃ q : ℚ, (B⁻¹*A*B) i j = q := by
  classical
  obtain ⟨I,hi,v,hc,hs,hv⟩ := h
  let e : Fin r ≃ I := Fintype.equivOfCardEq (by simpa using hc.symm)
  let B : Mat r := fun i j => v (e j) i
  have hh : B.mulVecLin.range = ⊤ := by
    rw [range_mulVecLin,show B.col = v ∘ e from rfl,e.surjective.range_comp,hs]
  have hn : IsUnit B.det := (isUnit_iff_isUnit_det B).mp
    (mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp hh))
  have hk (j : Fin r) : B⁻¹.mulVec (v (e j)) = (1 : Mat r).col j :=
    congrArg (fun M : Mat r => M.col j) (nonsing_inv_mul B hn)
  refine ⟨B,hn.ne_zero,fun i j => ?_⟩
  rw [mul_assoc]
  change ∃ q : ℚ, B⁻¹.mulVec (A.mulVecLin (v (e j))) i = q
  obtain ⟨q,hq|⟨k,hq⟩⟩ := hv (e j)
  · rw [hq,mulVec_smul,hk]
    refine ⟨if i = j then q else 0,?_⟩
    by_cases he : i = j <;> simp [he,Matrix.col_apply]
  obtain ⟨l,rfl⟩ := e.surjective k
  rw [hq,mulVec_add,mulVec_smul,hk,hk]
  refine ⟨(if i = j then q else 0) + (if i = l then 1 else 0),?_⟩
  simp only [Rat.cast_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply,Matrix.one_apply]
  split_ifs <;> simp

def Similar (A B : Mat r) : Prop := ∃ T : Mat r, T.det ≠ 0 ∧ B*T = T*A

theorem similar_of_unitSpectrum (h : UnitSpectrum A) (σ : ArithmeticAut) : Similar A (A.map σ) := by
  have ha : rationalAction A.mulVecLin := rationalAction_of_spectrum _ fun v c hv he => by
    obtain ⟨q,_,_,hq⟩ := h v c hv he
    exact ⟨q,hq⟩
  obtain ⟨B,hB,hq⟩ := basis_of_rationalAction ha
  let S := σ.toRingHom.mapMatrix (m := Fin r)
  let C := B⁻¹*A*B
  have he : S C = C := by
    apply Matrix.ext
    intro i j
    change σ (C i j) = C i j
    obtain ⟨q,h⟩ := hq i j
    rw [show C i j = q from h,map_ratCast]
  have hu := isUnit_iff_ne_zero.mpr hB
  have hh : A*B = B*C := by simp [C,mul_assoc,mul_nonsing_inv_cancel_left _ _ hu]
  have hs : S A * S B = S B * C := by rw [← map_mul,hh,map_mul,he]
  refine ⟨S B * B⁻¹,?_,?_⟩
  · rw [det_mul,show (S B).det = σ B.det from (σ.toRingHom.map_det B).symm]
    exact mul_ne_zero ((map_ne_zero σ.toRingHom).mpr hB) (B.isUnit_nonsing_inv_det hu).ne_zero
  change S A * (S B * B⁻¹) = S B * B⁻¹ * A
  rw [← mul_assoc,hs,show C = B⁻¹*A*B from rfl]
  simp only [mul_assoc,mul_nonsing_inv _ hu,mul_one]

theorem Similar.smul {B : Mat r} (h : Similar A B) (c : ℂ) : Similar (c • A) (c • B) := by
  obtain ⟨T,hT,he⟩ := h
  exact ⟨T,hT,by rw [smul_mul_assoc,mul_smul_comm,he]⟩

end
end ZilberPink.Fuchsian.Physical
