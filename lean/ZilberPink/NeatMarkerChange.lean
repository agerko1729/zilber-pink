import ZilberPink.NeatMarkerSigns
import ZilberPink.NeatMarkerBasis

/-! The signs trivialize the changes of elliptic marking on every overlap. -/

namespace ZilberPink.Legendre.NeatMarker

open Patch
noncomputable section

def basis (i : Patch) (a b : ℂ) : M4ˣ :=
  red (sheet unit i) * red (lift unit (sign (firstSign i a)) (sign (secondSign i b)))

theorem basis_eq {a b z : ℂ} (ha : a^2 = z) (hb : b^2 = 1 - z) (hn : z.im ≠ 0) (i : Patch) :
    basis i a b = red (sheet (shift z) i) * red (lift unit (sign a.re) (sign b.re)) := by
  have ha' : 2*a.re*a.im = z.im := by
    have h := congrArg Complex.im ha
    simp only [pow_two,Complex.mul_im] at h
    linarith
  have hb' : 2*b.re*(-b.im) = z.im := by
    have h := congrArg Complex.im hb
    simp only [pow_two,Complex.mul_im,Complex.sub_im,Complex.one_im] at h
    linarith
  cases i
  · simp [basis,firstSign,secondSign,sheet]
  · change red (sheet unit .left) * red (lift unit (sign a.im) (sign b.re)) = _
    rw [sign_mul ha' hn,shift]
    split_ifs
    · rfl
    exact switch_left _ _ _ (sign_zero_or_two _) (sign_zero_or_two _)
  change red (sheet unit .right) * red (lift unit (sign a.re) (sign (-b.im))) = _
  rw [sign_mul hb' hn,shift]
  split_ifs
  · rfl
  exact switch_right _ _ _ (sign_zero_or_two _) (sign_zero_or_two _)

theorem transition_basis {i j : Patch} {a b z : ℂ} (ha : a^2 = z) (hb : b^2 = 1 - z)
    (hi : z ∈ i.region) (hj : z ∈ j.region) :
    red (transition i j z) * basis j a b = basis i a b := by
  by_cases h : i = j
  · subst j
    rw [transition_self,map_one,one_mul]
  have hn := overlap hi hj h
  rw [basis_eq ha hb hn,basis_eq ha hb hn,transition,map_mul,map_inv,mul_assoc,inv_mul_cancel_left]

end
end ZilberPink.Legendre.NeatMarker
