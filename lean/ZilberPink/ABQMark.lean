import ZilberPink.ABQShift
import ZilberPink.ABGMark
import ZilberPink.ABGMatrix

/-!
# Reading a marking from matrix digits

If a shift of s digits clears the enlarged lattice, m+s
digits of the original matrix suffice to compute its
entire marking on every band of width at most m.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace MatrixRows

variable {Γ : Type} [Group Γ] {r : ℕ} (τ : Γ →* Matrix (Fin r) (Fin r) R) (d : ℕ)

def atDigits (m : ℕ) : Γ →* Matrix (Fin r) (Fin r) (ZMod (2^m)) :=
  (PadicInt.toZModPow m).mapMatrix.toMonoidHom.comp τ

theorem same_row {m : ℕ} {g h : Γ} (he : atDigits τ m g = atDigits τ m h) (p : lattice τ d) :
    PadicInt.toZModPow m ((action τ d).row g p) = PadicInt.toZModPow m ((action τ d).row h p) := by
  obtain ⟨q,hq⟩ := p.property
  rw [row_eq,row_eq,← hq]
  let C := PadicInt.toZModPow (p := 2) m
  change C (MvPolynomial.eval (coordinates (τ g)) q.val) = C (MvPolynomial.eval (coordinates (τ h)) q.val)
  rw [MvPolynomial.eval₂_comp,MvPolynomial.eval₂_comp]
  exact congrArg (fun x => MvPolynomial.eval₂ C (coordinates x) q.val) he

theorem same_test {s m : ℕ} (hs : (action τ d).Clears s)
    {g h : Γ} (he : atDigits τ (s+m) g = atDigits τ (s+m) h) (x : (action τ d).Enlargement) :
    (action τ d).test m g x = (action τ d).test m h x := by
  let A := action τ d
  obtain ⟨v,hv⟩ := hs (show (2:R)^s • x ∈ multiples A.Enlargement s from ⟨x,rfl⟩)
  have hh := (digit_eq _ _ _).mp (same_row τ d he v)
  change (2:R)^(s+m) ∣ A.embedding v (A.translated g) - A.embedding v (A.translated h) at hh
  rw [hv,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,← mul_sub,pow_add] at hh
  apply (digit_eq _ _ _).mpr
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (two_ne_zero : (2:R) ≠ 0))).mp hh

theorem same_mark (S : (action τ d).Translates) {s m : ℕ} (hs : (action τ d).Clears s)
    {g h : Γ} (he : atDigits τ (s+m) g = atDigits τ (s+m) h) : S.mark m g = S.mark m h := by
  funext i j
  simp only [Action.Translates.mark,Action.test_act]
  apply same_test τ d hs
  rw [map_mul,map_mul,he]

end MatrixRows

end
end ZilberPink.DyadicOrbit
