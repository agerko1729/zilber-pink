import ZilberPink.SpinLiftHyperbolic
import ZilberPink.SpinSquareConic
import ZilberPink.TransportForm

/-!
# Coordinates for a rational polarization with a rational null ray
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

theorem Isotropic.coordinates {Q : Square 3 ℚ} (h : Isotropic Q) (hs : Q.transpose = Q) (hn : Q.det ≠ 0) :
    ∃ e : RationalChange 3, SplitForm (e.pushPairing Q) := by
  obtain ⟨u,v,w,huu,hvv,huv,huw,hvw,hw⟩ := h.split hs hn
  let c := -qpair Q w w
  have hc : c ≠ 0 := neg_ne_zero.mpr hw
  let R : Square 3 ℚ := !![0,0,c/2;0,-c,0;c/2,0,0]
  let C : Square 3 ℚ := transpose ![(c/2) • u,w,v]
  have he : C.transpose * Q * C = R := by
    ext i j
    rw [mul_assoc]
    change qpair Q (C.col i) (C.col j) = R i j
    have h₀ : C.col 0 = (c/2) • u := rfl
    have h₁ : C.col 1 = w := rfl
    have h₂ : C.col 2 = v := rfl
    fin_cases i <;> fin_cases j <;>
      simp [h₀,h₁,h₂,qpair_smul,qpair_right_smul,qpair_symm hs w u,qpair_symm hs v u,
        qpair_symm hs w v,huu,hvv,huv,huw,hvw,c,R]
  have hd : C.det ≠ 0 := by
    intro hz
    have hm : R.det = 0 := by rw [←he,det_mul,hz,mul_zero]
    simp [R,det_fin_three,hc] at hm
  let e := (changeOfMatrix C hd)⁻¹
  have hm : e.reverse.rationalLeft = C := Matrix.map_injective (algebraMap ℚ ℂ).injective
    (e.reverse.map_rationalLeft)
  have ht : e.pushPairing Q = R := by rw [RationalChange.pushPairing,hm,he]
  refine ⟨e,(c:ℂ),Rat.cast_ne_zero.mpr hc,fun x => ?_⟩
  rw [ht]
  simp [R,pairing,quad,Fin.sum_univ_three]
  ring

end
end ZilberPink.Fuchsian.SpinSquare
