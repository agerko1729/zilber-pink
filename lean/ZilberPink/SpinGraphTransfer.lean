import ZilberPink.SpinGraphPencil
import ZilberPink.PointRealizationRepresentation

/-!
# A rational subquotient certificate from the highest line
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

variable {Q : Square 3 ℚ} {a : Fin 3 → ℤ} {B : Mat 3} {τ : ℂ}

def embedding (e : RationalChange 3) : RationalSubquotient (2*2) 3 where
  m := 3
  inclusion := pencilMap * e.l
  projection := 1
  inj := by
    intro x y he
    simp only [←mulVec_mulVec] at he
    have hi := congrArg e.v.mulVec (pencilMap_injective he)
    simpa only [mulVec_mulVec,e.vl,one_mulVec] using hi
  surj := fun x => ⟨x,one_mulVec x⟩
  rational_inclusion σ := by rw [Matrix.map_mul,pencilMap_map,e.map_l_aut]
  rational_projection σ := by simp

theorem SplitForm.intertwines {e : RationalChange 3} (h : SplitForm (e.pushPairing Q))
    (hB : Polarized 0 a Q B) (hs : Shape a) (ht : 0 < τ.im) (ha : axis τ ∈ piece a (e.l*B) 1)
    {z : ℂ} (hz : z ≠ 0) :
    (embedding e).Intertwines
      (torusOperator 0 (EndHodge.label UpperCharts.label) (EndHodge.action (UpperCharts.splitting τ)) z)
      (torusOperator 0 a B z) := by
  let R := pencilMap * e.l
  let U := torusOperator 0 (EndHodge.label UpperCharts.label) (EndHodge.action (UpperCharts.splitting τ)) z
  let T := torusOperator 0 a B z
  have hE := e.polarized_pushPairing hB
  have hh (j : Fin 3) : U.mulVec (R.mulVec (B.col j)) = R.mulVec (T.mulVec (B.col j)) := by
    have hi : (e.l*B).col j ∈ piece a (e.l*B) (a j) := column_in_piece a (e.l*B) j
    have hp := h.pencil_piece hE ht ha (hs.hi j) (hs.lo j) hi
    have he : R.mulVec (B.col j) = pencilMap.mulVec ((e.l*B).col j) := by
      rw [show R = pencilMap*e.l from rfl,←mulVec_mulVec];rfl
    rw [←he] at hp
    have h₁ := (weightZero_piece_iff (EndHodge.polarized (UpperCharts.polarized ht)).basis _ _).mp hp z hz
    have h₂ := (weightZero_piece_iff hB.basis _ _).mp (column_in_piece a B j) z hz
    exact h₁.trans (by rw [show T.mulVec (B.col j) = _ from h₂,mulVec_smul];rfl)
  have hm : (U*R)*B = (R*T)*B := by
    ext i j
    have he := hh j
    simp only [mulVec_mulVec] at he
    exact congrFun he i
  refine ⟨T,?_,?_⟩
  · change U*R = R*T
    have he := congrArg (fun C : Matrix (Fin (2*2)) (Fin 3) ℂ => C * B⁻¹) hm
    simpa only [Matrix.mul_assoc,mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB.basis),Matrix.mul_one] using he
  change 1*T = T*1
  simp

end
end ZilberPink.Fuchsian.SpinSquare
