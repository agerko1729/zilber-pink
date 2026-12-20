import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

/-! The lattice sums for periods 1 and τ in terms of the normalized
Eisenstein series of weights four and six. -/

namespace ZilberPink.Schneider

open UpperHalfPlane ModularForm EisensteinSeries
noncomputable section

def normalizedPair (τ : ℍ) : PeriodPair where
  ω₁ := 1
  ω₂ := τ
  indep := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    rw [Fin.sum_univ_two] at hc
    change c 0 • (1:ℂ) + c 1 • (τ:ℂ) = 0 at hc
    have hi := congrArg Complex.im hc
    have h : c 1 * (τ:ℂ).im = 0 := by simpa using hi
    have h₁ := (mul_eq_zero.mp h).resolve_right τ.im_pos.ne'
    rw [h₁,zero_smul,add_zero] at hc
    fin_cases i
    · simpa using congrArg Complex.re hc
    exact h₁

theorem normalizedPair_G (τ : ℍ) {k : ℕ} (hk : 3 ≤ k) :
    (normalizedPair τ).G k = 2 * riemannZeta k * E hk τ := by
  let L := normalizedPair τ
  let e : (Fin 2 → ℤ) ≃ L.lattice :=
    ((finTwoArrowEquiv ℤ).trans (Equiv.prodComm ℤ ℤ)).trans L.latticeEquivProd.symm.toEquiv
  have he (v : Fin 2 → ℤ) : (e v : ℂ) = (v 0:ℂ) * (τ:ℂ) + v 1 := by
    change ((L.latticeEquivProd.symm (v 1,v 0)).val : ℂ) = _
    rw [L.latticeEquiv_symm_apply]
    change (v 1:ℂ) * 1 + (v 0:ℂ) * τ = _
    rw [mul_one,add_comm]
  have hG : L.G k = ∑' v : Fin 2 → ℤ, eisSummand k v τ := by
    rw [PeriodPair.G,← e.tsum_eq]
    exact tsum_congr fun v => by simp only [he,eisSummand,zpow_neg,zpow_natCast]
  rw [hG,tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk,
    show E hk τ = (1/2:ℂ) • eisensteinSeriesSIF (N:=1) 0 k τ from rfl,
    eisensteinSeriesSIF_apply,smul_eq_mul]
  ring

theorem normalizedPair_g₂ (τ : ℍ) :
    (normalizedPair τ).g₂ = (4/3:ℂ) * (Real.pi:ℂ)^4 * E₄ τ := by
  have h := riemannZeta_two_mul_nat (k:=2) (by decide)
  norm_num [show bernoulli 4 = -1/30 by decide +kernel] at h
  rw [PeriodPair.g₂,normalizedPair_G τ (by decide : 3 ≤ 4)]
  change 60 * (2 * riemannZeta 4 * E₄ τ) = _
  rw [h]
  ring

theorem normalizedPair_g₃ (τ : ℍ) :
    (normalizedPair τ).g₃ = (8/27:ℂ) * (Real.pi:ℂ)^6 * E₆ τ := by
  have h := riemannZeta_two_mul_nat (k:=3) (by decide)
  norm_num [show bernoulli 6 = 1/42 by decide +kernel] at h
  rw [PeriodPair.g₃,normalizedPair_G τ (by decide : 3 ≤ 6)]
  change 140 * (2 * riemannZeta 6 * E₆ τ) = _
  rw [h]
  ring

end
end ZilberPink.Schneider
