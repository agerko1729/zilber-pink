import ZilberPink.SchneiderInvariants
import ZilberPink.NodeHeckeInvariant
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Algebraic.Integral

/-! A common dilation makes both Weierstrass invariants algebraic when
the modular invariant is algebraic. This includes the elliptic points. -/

namespace ZilberPink.Schneider

open UpperHalfPlane ModularForm EisensteinSeries Legendre Legendre.CM
noncomputable section

theorem eisen_quotients (τ : ℂ) (hτ : 0 < τ.im) :
    E₄ (⟨τ,hτ⟩ : ℍ)^3 / Node.disc τ = Delta.J τ + 768 ∧
    E₆ (⟨τ,hτ⟩ : ℍ)^2 / Node.disc τ = Delta.J τ - 960 := by
  have h := Node.ratio_eq hτ
  rw [Node.ratio,Node.eisen,Node.lift,ofComplex_apply_of_im_pos hτ] at h
  have hd : Node.disc τ = (E₄ (⟨τ,hτ⟩ : ℍ)^3 - E₆ (⟨τ,hτ⟩ : ℍ)^2) / 1728 := by
    rw [Node.disc,Node.lift,ofComplex_apply_of_im_pos hτ]
    exact discriminant_eq_E₄_cube_sub_E₆_sq _
  refine ⟨?_,h⟩
  rw [div_eq_iff (Node.disc_ne hτ)] at h ⊢
  linear_combination h - 1728 * hd

theorem exists_scaled (τ : ℂ) (hτ : 0 < τ.im) (ha : IsAlgebraic ℚ (Delta.J τ + 768)) :
    ∃ (L : PeriodPair) (w : ℂ), L.ω₁ = 1 ∧ L.ω₂ = τ ∧ w ≠ 0 ∧
      IsAlgebraic ℚ (L.g₂ * w^4) ∧ IsAlgebraic ℚ (L.g₃ * w^6) := by
  let z : ℍ := ⟨τ,hτ⟩
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd := Node.disc_ne hτ
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (((Real.pi : ℂ)^12 * Node.disc τ)⁻¹) (by decide : 0 < 12)
  have hn : w ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 12 ≠ 0)] at hw
    exact (inv_ne_zero (mul_ne_zero (pow_ne_zero _ hπ) hd)) hw.symm
  obtain ⟨he,hf⟩ := eisen_quotients τ hτ
  have hb : IsAlgebraic ℚ (Delta.J τ - 960) := by
    rw [show Delta.J τ - 960 = Delta.J τ + 768 - 1728 by ring]
    exact ha.sub (by simpa using isAlgebraic_nat (R:=ℚ) (A:=ℂ) 1728)
  refine ⟨normalizedPair z,w,rfl,rfl,hn,?_,?_⟩
  · apply IsAlgebraic.of_pow (n:=3) (by decide)
    have ht : ((normalizedPair z).g₂ * w^4)^3 = (4/3:ℂ)^3 * (E₄ z^3 / Node.disc τ) := by
      rw [normalizedPair_g₂,mul_pow,← pow_mul w,show 4*3=12 by decide,hw]
      field_simp
    rw [ht,he]
    have hc : IsAlgebraic ℚ (4/3:ℂ) := by simpa using isAlgebraic_algebraMap (A:=ℂ) (4/3:ℚ)
    exact (hc.pow _).mul ha
  apply IsAlgebraic.of_pow (n:=2) (by decide)
  have ht : ((normalizedPair z).g₃ * w^6)^2 = (8/27:ℂ)^2 * (E₆ z^2 / Node.disc τ) := by
    rw [normalizedPair_g₃,mul_pow,← pow_mul w,show 6*2=12 by decide,hw]
    field_simp
  rw [ht,hf]
  have hc : IsAlgebraic ℚ (8/27:ℂ) := by simpa using isAlgebraic_algebraMap (A:=ℂ) (8/27:ℚ)
  exact (hc.pow _).mul hb

end
end ZilberPink.Schneider
