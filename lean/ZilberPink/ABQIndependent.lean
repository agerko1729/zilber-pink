import ZilberPink.ABQIntegral

/-!
# Extending independence on the integral quotient

For a rational group, the space of linear relations
among integral polynomial functions is spanned by
relations fixed by every automorphism of the complex field.
-/

namespace ZilberPink.Coordinates.Jets

open Module Set MvPolynomial
noncomputable section

variable {r : ℕ} (G : Set (Mat r)) (d : ℕ)

variable {I : Type} [Fintype I] (v : I → integralPolynomials G d)

private def relations : Submodule ℂ (Matrix I Unit ℂ) where
  carrier := {a | ∀ B, ∑ i, a i () * (v i).val.val B = 0}
  zero_mem' := by simp
  add_mem' ha hu B := by simp only [Matrix.add_apply,add_mul,Finset.sum_add_distrib,ha B,hu B,add_zero]
  smul_mem' c a ha B := by simp only [Matrix.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,ha B,mul_zero]

private theorem map_relation (hG : RationalGroup G) (σ : ℂ ≃+* ℂ) (a : Matrix I Unit ℂ)
    (ha : a ∈ relations G d v) : a.map σ ∈ relations G d v := by
  intro B
  let T : G := ⟨B.val.map σ.symm,hG.map_mem σ.symm B.property⟩
  have he (i : I) : σ ((v i).val.val T) = (v i).val.val B := by
    rw [← integral_equivariant G d hG]
    exact congrArg (v i).val.val (Subtype.ext (Matrix.ext fun _ _ => σ.apply_symm_apply _))
  simpa only [map_sum,map_mul,he,map_zero,Matrix.map_apply] using congrArg σ (ha T)

theorem independent_integral (hG : RationalGroup G) (hi : LinearIndependent ℤ v) :
    LinearIndependent ℂ (fun i => (v i).val) := by
  let L := ((groupPolynomials G d).subtype.restrictScalars ℤ).comp (integralPolynomials G d).subtype
  have hL : Function.Injective L := fun _ _ h => Subtype.ext (Subtype.ext h)
  have hq := (LinearIndependent.iff_fractionRing ℤ ℚ).mp (hi.map' _ (LinearMap.ker_eq_bot.mpr hL))
  have hr : relations G d v ≤ ⊥ := by
    rw [← FixedSpan.span_fixed _ (map_relation G d v hG),Submodule.span_le]
    rintro a ⟨ha,hf⟩
    have hc (i : I) : ∃ x : ℚ, (x:ℂ) = a i () :=
      rational_of_fixed fun σ => congrFun (congrFun (hf σ) i) ()
    choose c hc using hc
    have hz : ∀ i, c i = 0 := by
      apply Fintype.linearIndependent_iff.mp hq
      funext B
      simp only [Finset.sum_apply,Pi.zero_apply,Algebra.smul_def]
      change ∑ i, (c i : ℂ) * (v i).val.val B = 0
      simpa only [hc] using ha B
    change a = 0
    ext i j
    cases j
    rw [← hc,hz]
    simp
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have hv : (fun i _ => a i) ∈ relations G d v := by
    intro B
    have he := congrArg (fun y => (groupPolynomials G d).subtype y B) ha
    simpa only [map_sum,map_smul,map_zero,Submodule.subtype_apply,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,
      smul_eq_mul] using he
  exact congrFun (congrFun (hr hv) i) ()

end
end ZilberPink.Coordinates.Jets
