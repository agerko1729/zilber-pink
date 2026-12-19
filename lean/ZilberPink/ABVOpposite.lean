import ZilberPink.ABVConjugation
import ZilberPink.ABVFlag
import ZilberPink.FilteredDetector

/-!
# Opposite Hodge pieces on the weight-zero quotient

For a weight-zero polarized splitting, conjugation
for the integral lattice exchanges opposite pieces.
-/

namespace ZilberPink.Coordinates.Jets

open Tensor Set Submodule
noncomputable section

variable {r : ℕ} {G : Set (Mat r)} (hG : RationalGroup G) (d : ℕ)
    {a : Fin r → ℤ} {B : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ} (hB : Polarized 0 a Q B)

include hB

private theorem conjugation_firstPiece_le (q : ℤ) :
    firstPiece G a B d q ≤ (firstPiece G a B d (-q)).comap (polynomialConjugation hG d) := by
  let T := B⁻¹ * B.map (starRingEnd ℂ)
  have he : B * T = B.map (starRingEnd ℂ) := by
    unfold T
    rw [← mul_assoc,B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB.basis),one_mul]
  apply span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  let v := (rho d 1 T).mulVec (Pi.single i 1)
  let W := firstPiece G a B d (-q)
  change polynomialConjugation hG d (flagMap G B d (Pi.single i 1)) ∈ W
  rw [polynomialConjugation_column]
  have hv : flagMap G (B.map (starRingEnd ℂ)) d (Pi.single i 1) = flagMap G B d v := by
    change _ = polynomialMap G d ((rho d 1 B).mulVec ((rho d 1 T).mulVec _))
    rw [Matrix.mulVec_mulVec,← rho_mul,he]
    rfl
  rw [hv,← (Pi.basisFun ℂ _).sum_repr v,map_sum]
  refine W.sum_mem fun j _ => ?_
  rw [map_smul,Pi.basisFun_repr,Pi.basisFun_apply]
  by_cases hj : v j = 0
  · rw [hj,zero_smul]; exact W.zero_mem
  have hn : rho d 1 T j i ≠ 0 := by simpa only [v,Matrix.mulVec_single_one,Matrix.col_apply] using hj
  have hh := rho_conj_weight hB hn
  simp only [weight_eq,mul_zero,sub_zero] at hh
  change firstIndex a i = q at hi
  have hj' : firstIndex a j = -q := by omega
  exact W.smul_mem _ (subset_span ⟨j,hj',rfl⟩)

theorem polynomialConjugation_opposite (q : ℤ) :
    polynomialConjugation hG d '' (firstPiece G a B d q : Set _) = (firstPiece G a B d (-q) : Set _) := by
  apply Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    exact conjugation_firstPiece_le hG d hB q hp
  intro p hp
  have hh := conjugation_firstPiece_le hG d hB (-q) hp
  rw [neg_neg] at hh
  exact ⟨_,hh,polynomialConjugation_involutive hG d p⟩

end
end ZilberPink.Coordinates.Jets
