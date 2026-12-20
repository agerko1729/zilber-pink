import ZilberPink.FlagDegreeMetric

/-!
# Reconstructing a polynomial column from bounded minors
-/

namespace ZilberPink.Coordinates.FlagDegree

open Matrix Filter HodgeMinors Plucker PlaneFlag
noncomputable section

variable {r k : ℕ} (B : PolMat r) (e s : Rows r k)

def vector (v : Vec k) (i : Fin r) : Polynomial ℂ :=
  ∑ j, Polynomial.C (v j) * minor B e (Function.update s j i)

theorem vector_degree {d : ℕ} (h : ∀ t, (minor B e t).natDegree ≤ d) (v : Vec k) (i : Fin r) :
    (vector B e s v i).natDegree ≤ d :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ _ => (Polynomial.natDegree_C_mul_le _ _).trans (h _)

private theorem wedge_update (A : Mat r) (j : Fin k) (i : Fin r) :
    wedge e A (Function.update s j i) = (columns e A * (A.submatrix s e).adjugate) i j := by
  have he : A.submatrix (Function.update s j i) e = (A.submatrix s e).updateRow j (columns e A i) := by
    ext u v
    by_cases hu : u = j
    · simp [hu,columns]
    simp [hu]
  change (A.submatrix (Function.update s j i) e).det = _
  rw [he,← cramer_transpose_apply,cramer_eq_adjugate_mulVec,← adjugate_transpose]
  simp only [mulVec,dotProduct,mul_apply,transpose_apply,mul_comm]

theorem vector_eval (v : Vec k) (z : ℂ) :
    (fun i => (vector B e s v i).eval z) =
      (columns e (evaluate B z)).mulVec (((evaluate B z).submatrix s e).adjugate.mulVec v) := by
  rw [mulVec_mulVec]
  ext i
  simp only [vector,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,eval_minor,
    wedge_update,mulVec,dotProduct,mul_comm]

variable {B e} {a : Fin r → ℤ} {p : ℤ}

theorem vector_mem (he : Select a p e) (v : Vec k) (z : ℂ) :
    (fun i => (vector B e s v i).eval z) ∈ step a (evaluate B z) p := by
  let u := ((evaluate B z).submatrix s e).adjugate.mulVec v
  have hc : columns e (evaluate B z) = evaluate B z * columns e 1 := by rw [← columns_mul,mul_one]
  rw [vector_eval,hc,← mulVec_mulVec]
  refine ⟨(columns e 1).mulVec u,fun i hi => ?_,rfl⟩
  change (∑ j, (1 : Mat r) i (e j) * u j) = 0
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [one_apply_ne (fun hj => hi ((he.range _).mp ⟨j,hj.symm⟩)),zero_mul]

theorem vector_center {j : Fin r} (he : Select a (a j) e) (z : ℂ)
    (hz : wedge e (evaluate B z) s ≠ 0) :
    ∃ v : Vec k, ∀ i, (vector B e s v i).eval z = evaluate B z i j := by
  obtain ⟨l,hl⟩ := (he.range j).mpr le_rfl
  let U := (evaluate B z).submatrix s e
  let v := U.det⁻¹ • U.mulVec (Pi.single l 1)
  have hh : U.adjugate.mulVec v = Pi.single l 1 := by
    rw [show v = U.det⁻¹ • U.mulVec (Pi.single l 1) from rfl,mulVec_smul,mulVec_mulVec,adjugate_mul,
      smul_mulVec,one_mulVec,smul_smul,inv_mul_cancel₀ (show U.det ≠ 0 from hz),one_smul]
  have hu := vector_eval B e s v z
  rw [show ((evaluate B z).submatrix s e).adjugate.mulVec v = _ from hh,mulVec_single_one] at hu
  exact ⟨v,fun i => by simpa only [col_apply,columns,submatrix_apply,id_eq,hl] using congrFun hu i⟩

end
end ZilberPink.Coordinates.FlagDegree
