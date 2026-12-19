import ZilberPink.EllipticFactorBracket
import ZilberPink.EllipticFactorSupport

/-!
# Intersecting supports by iterated Lie brackets

In a conjugate basis, conjugation exchanges the lowering
and raising directions. The double bracket multiplies the
lowering entry by the product of two other entries.
-/

namespace ZilberPink.Legendre.Factors.Decomposition

open Coordinates Coupled UpperCharts
noncomputable section

private def flip : Mat 2 := !![0,1;1,0]

private theorem conjugate_lower {t c : ℂ} (ht : 0 < t.im) {X : Mat 2}
    (h : unrot (splitting t) X = N c) :
    unrot (splitting t) (X.map (starRingEnd ℂ)) = (N (star c)).transpose := by
  let S := splitting t
  have hs : IsUnit S.det := isUnit_iff_ne_zero.mpr (polarized ht).basis
  let σ := starRingEnd ℂ
  have ht' : X*S = S*N c := by
    rw [← h]
    change X*S = S*(S⁻¹*X*S)
    rw [← mul_assoc,← mul_assoc,S.mul_nonsing_inv hs,one_mul]
  have hu : S.map σ * flip = S := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S,splitting,frame,σ,flip,Matrix.mul_apply,Fin.sum_univ_two]
  have hn : (N c).map σ * flip = flip * (N (star c)).transpose := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N,σ,flip,Matrix.mul_apply,Fin.sum_univ_two]
  have he := congrArg (fun T : Mat 2 => T.map σ * flip) ht'
  dsimp only at he
  rw [Matrix.map_mul,Matrix.map_mul,mul_assoc,hu,mul_assoc,hn,← mul_assoc,hu] at he
  change S⁻¹*X.map σ*S = _
  rw [mul_assoc,he,← mul_assoc,S.nonsing_inv_mul hs,one_mul]

private theorem br_triple (t c : ℂ) :
    br (br (N t) (N c).transpose) (N t) 1 0 = 2*t*t*c := by
  simp only [br,Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two]
  simp [N]
  ring

variable {r : ℕ} {I : Type} {a : Fin r → ℤ} {H : Mat r} {u : I → ℂ} (P : Decomposition a H u)

theorem intersects : Intersects P.directions := by
  intro v hv w hw
  obtain ⟨T,hT,ht⟩ := P.lift_lower hv
  obtain ⟨X,hX,hx⟩ := P.lift_lower hw
  let B := X.map (starRingEnd ℂ)
  have hB : B ∈ P.J := (rational_pointGroup 1 a H P.basis).conj_mem_lie hX
  have hb (i : I) : P.coord i B = (N (star (8*w i))).transpose := by
    have he : (P.q i).l B = ((P.q i).l X).map (starRingEnd ℂ) :=
      (P.q i).l_map (starRingAut (R := ℂ)) X
    rw [coord,LinearMap.comp_apply,he]
    exact conjugate_lower (P.pos i) (hx i)
  let Y := bracket (bracket T B) T
  have hY : Y ∈ P.J := P.bracket_mem (P.bracket_mem hT hB) hT
  refine ⟨P.lower Y,⟨Y,hY,rfl⟩,?_⟩
  intro i
  change P.coord i (bracket (bracket T B) T) 1 0 ≠ 0 ↔ _
  rw [P.coord_bracket i (P.bracket_mem hT hB) hT,P.coord_bracket i hT hB,ht,hb,br_triple]
  simp

end
end ZilberPink.Legendre.Factors.Decomposition
