import ZilberPink.ACVDilation
import ZilberPink.ACAIsometry

/-!
# The weight-zero part of the rational polarization
-/

namespace ZilberPink.Coordinates.WeightEstimate.Chains

open Matrix NormedSpace

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H : ℂ → Mat r}
  {N : Mat r} (D : Chains N) (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N)

def weights : Finset ℤ := Finset.univ.image D.grade

theorem grade_mem (s : D.Index) : D.grade s ∈ D.weights :=
  Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩

include hr in
theorem project_fixed (σ : ℂ ≃+* ℂ) (k : ℤ) : σ.mapMatrix (D.project k) = D.project k := by
  apply D.graded_fixed (hr σ)
  intro j
  split <;> simp

def rationalProject (k : ℤ) : Matrix (Fin r) (Fin r) ℚ := fun i j =>
  (rational_of_fixed fun σ => congrArg (fun A : Mat r => A i j) (D.project_fixed hr σ k)).choose

theorem map_rationalProject (k : ℤ) : (D.rationalProject hr k).map (algebraMap ℚ ℂ) = D.project k :=
  Matrix.ext fun i j => (rational_of_fixed fun σ =>
    congrArg (fun A : Mat r => A i j) (D.project_fixed hr σ k)).choose_spec

def gradedForm (Q : Matrix (Fin r) (Fin r) ℚ) :=
  ∑ k ∈ D.weights, (D.rationalProject hr k).transpose * Q * D.rationalProject hr (-k)

theorem gradedForm_eq (u v : Vec r) :
    pairing (D.gradedForm hr Q) u v =
      ∑ k ∈ D.weights, pairing Q ((D.project k).mulVec u) ((D.project (-k)).mulVec v) := by
  rw [pairing_eq_dotProduct]
  change dotProduct u (((algebraMap ℚ ℂ).mapMatrix (D.gradedForm hr Q)).mulVec v) = _
  rw [gradedForm,map_sum,sum_mulVec,dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change dotProduct u (((_ * Q * _).map (algebraMap ℚ ℂ)).mulVec v) = _
  rw [Matrix.map_mul,Matrix.map_mul,transpose_map,D.map_rationalProject,D.map_rationalProject,
    ← mulVec_mulVec,← mulVec_mulVec,dotProduct_transpose_mulVec,dotProduct_comm,pairing_eq_dotProduct]

theorem gradedForm_basis (i j : D.Index) :
    pairing (D.gradedForm hr Q) (D.B i) (D.B j) =
      if D.grade i + D.grade j = 0 then pairing Q (D.B i) (D.B j) else 0 := by
  rw [D.gradedForm_eq,Finset.sum_eq_single_of_mem _ (D.grade_mem i)]
  · simp only [project,D.graded_basis,ite_true,one_smul]
    by_cases h : D.grade i + D.grade j = 0
    · rw [if_pos h,if_pos (by omega : D.grade j = -D.grade i),one_smul]
    rw [if_neg h,if_neg (by omega : D.grade j ≠ -D.grade i),zero_smul]
    simp [pairing]
  intro k _ hk
  rw [project,D.graded_basis,if_neg hk.symm,zero_smul]
  simp [pairing]

theorem pairing_negative (h : Shift w a Q H (exp N)) (hn : IsNilpotent N)
    (i j : D.Index) (hk : D.grade i + D.grade j < 0) : pairing Q (D.B i) (D.B j) = 0 := by
  have hb (i j : D.Index) (hp : D.l j.1 < i.2.val + j.2.val) : pairing Q (D.B i) (D.B j) = 0 := by
    rw [D.basis_eq i,h.adjoint_pow hn]
    obtain ⟨b,c⟩ := j
    rw [D.shifted,dif_neg (by simpa using hp)]
    simp [pairing]
  unfold grade at hk
  by_cases he : D.l j.1 < i.2.val + j.2.val
  · exact hb i j he
  have hp : D.l i.1 < j.2.val + i.2.val := by omega
  have hh : pairing Q (D.B i) (D.B j) = (-1:ℂ)^w * pairing Q (D.B j) (D.B i) := by
    unfold pairing
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [(h.horizontal Complex.I (by simp)).1.parity c b]
    push_cast
    ac_rfl
  rw [hh,hb j i hp,mul_zero]

theorem grade_Y (k : ℤ) : D.project k * D.Y = (k:ℂ) • D.project k := by
  apply D.matrix_ext
  intro s
  simp only [← mulVec_mulVec,D.Y_basis,mulVec_smul,smul_mulVec,project,D.graded_basis]
  split <;> simp_all

theorem skew_Y (u v : Vec r) :
    pairing (D.gradedForm hr Q) (D.Y.mulVec u) v = -pairing (D.gradedForm hr Q) u (D.Y.mulVec v) := by
  simp only [D.gradedForm_eq,mulVec_mulVec,D.grade_Y,smul_mulVec,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [pairing_eq_dotProduct,smul_dotProduct,mulVec_smul,dotProduct_smul,smul_eq_mul,Int.cast_neg,neg_mul,neg_neg]

end
end ZilberPink.Coordinates.WeightEstimate.Chains
