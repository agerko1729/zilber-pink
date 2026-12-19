import ZilberPink.QTData
import ZilberPink.QPHeight

/-!
# The compositum with the coefficient field of a varying test
-/

namespace ZilberPink.Separation

open MvPolynomial

theorem clear_test {d k : ℕ} {p : MvPolynomial (Fin d) ℂ}
    (hp : p ∈ Precision.tests (Fin d) k) (L : CoeffField) [NumberField L] :
    ∃ (J : CoeffField) (_ : NumberField J) (N : ℕ), L ≤ J ∧
      Module.finrank ℚ J ≤ Module.finrank ℚ L * k ∧ 0 < N ∧
      N ≤ 2^(k^2 * p.support.card) ∧ ClearPoly J N (k^2) p := by
  classical
  obtain ⟨K,hK,hF,σ,q,hd,_,hh,hq⟩ := hp
  letI := hK
  letI := hF
  let F := σ.toRatAlgHom.fieldRange
  let e : K ≃ₐ[ℚ] F := AlgEquiv.ofInjective σ.toRatAlgHom σ.injective
  have : FiniteDimensional ℚ F := e.toLinearEquiv.finiteDimensional
  let J := L ⊔ F
  have : NumberField J := NumberField.of_module_finite ℚ J
  let φ : K →+* J := (IntermediateField.inclusion (show F ≤ J from le_sup_right)).toRingHom.comp
    e.toRingEquiv.toRingHom
  have hj : Module.finrank ℚ J ≤ Module.finrank ℚ L * k :=
    (IntermediateField.finrank_sup_le L F).trans (Nat.mul_le_mul_left _ (e.toLinearEquiv.finrank_eq.symm.le.trans hd))
  have hv (i : Fin d →₀ ℕ) : Height.mulHeight₁ (q.coeff i) ≤ (2 : ℝ)^(k^2) := by
    apply (Real.log_le_log_iff (Height.mulHeight₁_pos _) (by positivity)).mp
    rw [Real.log_pow, pow_two, Nat.cast_mul, ← Height.logHeight₁_eq_log_mulHeight₁]
    refine (hh i).trans ?_
    gcongr
  have ht (i : Fin d →₀ ℕ) : (φ (q.coeff i) : ℂ) = p.coeff i := by
    rw [hq,coeff_map]
    rfl
  obtain ⟨N,hN,hn,h⟩ := common_denominator (s := p.support) (x := fun i => p.coeff i)
    (fun i _ => ht i ▸ clear_of_height φ (hv i))
  refine ⟨J,inferInstance,N,le_sup_left,hj,hN,hn,?_⟩
  intro i
  by_cases hi : i ∈ p.support
  · exact h i hi
  rw [notMem_support_iff.mp hi]
  exact Clear.zero ..

end ZilberPink.Separation
