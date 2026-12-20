import ZilberPink.SpinConjugateQuotient
import ZilberPink.SpinGraphBranch

/-! Transfer of the conic identity and the nonstationary period ratio. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Infinitesimal Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open OrbitDescent.Jet
variable {σ : ArithmeticAut} {G G' : ℂ → Mat 3} {H H' : ℂ → Mat 2}

private theorem paired_inverse (h : ∀ i j, GermPair σ (fun t => H t i j) (fun t => H' t i j))
    (hd : (H 0).det ≠ 0) (i j : Fin 2) :
    GermPair σ (fun t => (H t)⁻¹ i j) (fun t => (H' t)⁻¹ i j) := by
  have he : GermPair σ (fun t => (H t).det) (fun t => (H' t).det) := by
    simp only [det_fin_two]
    exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
  have hk : GermPair σ (fun t => (H t).adjugate i j) (fun t => (H' t).adjugate i j) := by
    fin_cases i <;> fin_cases j <;> simp only [adjugate_fin_two]
    · exact h 1 1
    · exact (h 0 1).neg
    · exact (h 1 0).neg
    · exact h 0 0
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact (he.inv hd).mul hk

theorem paired_conic {j : Fin 3}
    (hg : ∀ i j, GermPair σ (fun t => G t i j) (fun t => G' t i j))
    (hh : ∀ i j, GermPair σ (fun t => H t i j) (fun t => H' t i j))
    (hd : (H 0).det ≠ 0) (hu : (H 0)⁻¹ 1 0 ≠ 0)
    (he : ∀ᶠ t in 𝓝 0, Related j (G t) (H t)) (hm : deriv (fun t => tau (H t)) 0 ≠ 0) :
    (H' 0)⁻¹ 1 0 ≠ 0 ∧ (∀ᶠ t in 𝓝 0, Related j (G' t) (H' t)) ∧ deriv (fun t => tau (H' t)) 0 ≠ 0 := by
  have h₀ := paired_inverse hh hd 0 0
  have h₁ := paired_inverse hh hd 1 0
  have ht : GermPair σ (fun t => tau (H t)) (fun t => tau (H' t)) := h₀.div h₁ hu
  refine ⟨(h₁.at_zero ▸ (map_ne_zero σ).mpr hu),?_,ht.derivative.at_zero ▸ (map_ne_zero σ).mpr hm⟩
  apply eventually_all.mpr
  intro i
  by_cases hi : i = j
  · exact Eventually.of_forall fun _ h => (h hi).elim
  have h : GermPair σ (fun t => (G t * sym (H t)⁻¹) i 0) (fun t => (G' t * sym (H' t)⁻¹) i 0) := by
    simp only [mul_apply,Fin.sum_univ_three,sym,pow_two]
    exact (((hg i 0).mul (h₀.mul h₀)).add ((hg i 1).mul (h₀.mul h₁))).add ((hg i 2).mul (h₁.mul h₁))
  exact (h.zero_iff.mp (he.mono fun _ h => h i hi)).mono fun _ h _ => h

end
end ZilberPink.Fuchsian.SpinSquare
