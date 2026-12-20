import ZilberPink.BoundaryFamilyShear
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas

/-! Rational polynomial formulas for the primary projections and
nilpotent part of a normalized logarithmic residue. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Matrix Set Coordinates HodgeMinors Polynomial
noncomputable section

variable {r m : ℕ} {T : Mat r} (D : Residue.Data T)

def eigen (i : Fin m) : ℚ := (i.val:ℚ)/m

theorem eigen_inj (hm : 0 < m) : Function.Injective (eigen (m:=m)) := by
  intro i j he
  exact Fin.ext (Nat.cast_injective ((div_left_inj' (Nat.cast_ne_zero.mpr hm.ne' : (m:ℚ) ≠ 0)).mp he))

theorem rat_matrix (c : ℚ) : algebraMap ℚ (Mat r) c = (c:ℂ) • (1:Mat r) := by
  rw [IsScalarTower.algebraMap_apply ℚ ℂ (Mat r),Algebra.algebraMap_eq_smul_one]
  rfl

theorem apply_rat_matrix {U A B : Mat r} (he : U*A = B*U) (f : Polynomial ℚ) :
    U * aeval A f = aeval B f * U := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,map_add,mul_add,add_mul,hf,hg]
  | monomial n c =>
    rw [←C_mul_X_pow_eq_monomial,map_mul,map_mul,aeval_C,aeval_C,map_pow,map_pow,aeval_X,aeval_X,
      rat_matrix,smul_mul_assoc,smul_mul_assoc,one_mul,one_mul,mul_smul_comm,smul_mul_assoc]
    exact congrArg ((c:ℂ) • ·) ((show SemiconjBy U A B from he).pow_right n).eq

def residuePart := (turn⁻¹*(D.m:ℂ)⁻¹) • D.N

theorem residue_eigen (i : Fin D.m) : turn⁻¹ * D.eigen i = (eigen i : ℂ) := by
  simp only [Residue.Data.eigen,eigen,Rat.cast_div,Rat.cast_natCast]
  field_simp [turn_ne,D.m_ne]

theorem kills_piece {k : ℕ} (hk : D.N^k = 0) (i : Fin D.m) :
    aeval (turn⁻¹ • D.L) ((X - C (eigen i))^k) * pieces D i = 0 := by
  let B := aeval (turn⁻¹ • D.L) (X - C (eigen i))
  have he : SemiconjBy (pieces D i) (residuePart D) B := by
    unfold SemiconjBy B residuePart pieces
    rw [map_sub,aeval_X,aeval_C,rat_matrix,Residue.Data.L,smul_add,smul_smul,sub_mul,add_mul,
      smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,one_mul,D.part_mul,smul_smul,residue_eigen,
      add_sub_cancel_left,mul_smul_comm,(Residue.commute_projection D.commute_S i).eq]
  rw [map_pow]
  change B^k * _ = _
  rw [←(he.pow_right k).eq,residuePart,smul_pow,hk,smul_zero,mul_zero]

theorem exists_piece_polynomial (i : Fin D.m) :
    ∃ p : Polynomial ℚ, aeval (turn⁻¹ • D.L) p = pieces D i := by
  obtain ⟨k,hk⟩ := D.nilp
  let M := turn⁻¹ • D.L
  let f := fun j : Fin D.m => (X - C (eigen j))^k
  let b := ∏ j ∈ Finset.univ.erase i, f j
  have hh : IsCoprime (f i) b := by
    apply IsCoprime.prod_right
    intro j hj
    exact (isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.mpr ((eigen_inj D.pos).ne (Finset.mem_erase.mp hj).1.symm)).isUnit).pow
  obtain ⟨u,v,he⟩ := hh
  have hz (p : Polynomial ℚ) (j : Fin D.m) (h : f j ∣ p) : aeval M p * pieces D j = 0 := by
    obtain ⟨w,rfl⟩ := h
    rw [mul_comm,map_mul,mul_assoc,show aeval M (f j) * pieces D j = 0 from kills_piece D hk j,mul_zero]
  refine ⟨v*b,?_⟩
  have hi : aeval M (v*b) * pieces D i = pieces D i := by
    have ha := congrArg (fun p => aeval M p * pieces D i) he
    simpa only [map_add,add_mul,hz (u*f i) i (dvd_mul_left ..),zero_add,map_one,one_mul] using ha
  have hn (j : Fin D.m) (hj : j ≠ i) : aeval M (v*b) * pieces D j = 0 :=
    hz _ j ((Finset.dvd_prod_of_mem f (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)).trans (dvd_mul_left ..))
  calc
    _ = ∑ j : Fin D.m, aeval M (v*b) * pieces D j := by
      rw [←Finset.mul_sum,show ∑ j, pieces D j = 1 from Residue.sum_projection D.S D.pos,mul_one]
    _ = _ := (Finset.sum_eq_single i (fun j _ hj => hn j hj) (by simp)).trans hi

theorem exists_residue_polynomials : ∃ (ps : Fin D.m → Polynomial ℚ) (n : Polynomial ℚ),
    (∀ i, aeval (turn⁻¹ • D.L) (ps i) = pieces D i) ∧ aeval (turn⁻¹ • D.L) n = residuePart D := by
  choose ps h using exists_piece_polynomial D
  refine ⟨ps,X - ∑ i, C (eigen i)*ps i,h,?_⟩
  simp only [map_sub,aeval_X,map_sum,map_mul,aeval_C,rat_matrix,smul_mul_assoc,one_mul,h]
  unfold Residue.Data.L Residue.Data.part residuePart pieces
  simp only [smul_add,Finset.smul_sum,smul_smul,residue_eigen,add_sub_cancel_left]

end
end ZilberPink.Fuchsian.BoundaryFamily
