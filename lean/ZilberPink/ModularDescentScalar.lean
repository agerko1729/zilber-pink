import ZilberPink.ModularDescentRational
import ZilberPink.ModularDescentMultiplicity
import ZilberPink.LieDescentScalar

/-!
# Arithmeticity of the nonconstant modular invariant

All finite punctures are algebraic. No bound is imposed
on their number or on the degree of the modular function.
-/

namespace ZilberPink.Legendre.ModularDescent

open Coordinates PlaneVariation AffineLine Fuchsian Filter Polynomial
open scoped Topology
noncomputable section

theorem avoids {i : Patch} {w : ℂ} (h : w ∈ i.region) : w ≠ 0 ∧ w ≠ 1 := by
  cases i
  · exact ⟨cut_ne_zero h,cut_ne_one h⟩
  all_goals constructor <;> rintro rfl <;> norm_num [Patch.region] at h

variable {P : Finset ℂ} (U : UpperCharts (model P))

theorem arithmetic_j (hP : ∀ t ∈ P, IsAlgebraic ℚ t) (hn : ¬ ∃ c, ∀ x, U.jValue x = c) :
    ∃ (n : ℕ) (p : Polynomial ℂ), (∀ k, IsAlgebraic ℚ (p.coeff k)) ∧
      ∀ z ∉ P, modularFunction U z = p.eval z / Fuchsian.poles P z ^ n := by
  obtain ⟨n,p,he⟩ := rational U hn
  let b := polePolynomial P ^ n
  let q := p-C 1728 * b
  have hb (z) : b.eval z = Fuchsian.poles P z ^ n := by rw [show b = _ from rfl,eval_pow,eval_polePolynomial]
  have hB (z) (hz : z ∉ P) : b.eval z ≠ 0 := by
    rw [hb]
    exact pow_ne_zero _ ((poles_ne_zero _ _).mpr hz)
  have h (z) (hz : z ∉ P) : p.eval z = modularFunction U z*b.eval z ∧
      q.eval z = (modularFunction U z-1728)*b.eval z := by
    have hh : p.eval z = modularFunction U z * b.eval z := by
      rw [he z hz,← hb,div_mul_cancel₀ _ (hB z hz)]
    exact ⟨hh,by rw [show q = _ from rfl,eval_sub,eval_mul,eval_C,hh,sub_mul]⟩
  have hh (x : Space P) : p.eval (coord x) = U.jValue x*b.eval (coord x) ∧
      q.eval (coord x) = (U.jValue x-1728)*b.eval (coord x) := by
    simpa only [modularFunction,Function.comp_apply,line_coord] using h (coord x) (coord_notMem x)
  have hp : p ≠ 0 := by
    intro he
    apply hn
    refine ⟨0,fun x => ?_⟩
    have ht := (hh x).1.symm
    rw [he,eval_zero] at ht
    exact (mul_eq_zero.mp ht).resolve_right (hB _ (coord_notMem x))
  have hq : q ≠ 0 := by
    intro he
    apply hn
    refine ⟨1728,fun x => ?_⟩
    have ht := (hh x).2.symm
    rw [he,eval_zero] at ht
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right (hB _ (coord_notMem x)))
  have hd : ¬ ∃ c, q = p * C c := by
    rintro ⟨c,hc⟩
    have ht (x : Space P) : U.jValue x * (1-c) = 1728 := by
      have hv := (hh x).2
      rw [hc,eval_mul,eval_C,(hh x).1] at hv
      apply mul_right_cancel₀ (hB _ (coord_notMem x))
      linear_combination -hv
    have hc' : 1-c ≠ 0 := by
      intro hk
      obtain ⟨x⟩ := (inferInstance : Nonempty (Space P))
      have hv := ht x
      rw [hk,mul_zero] at hv
      norm_num at hv
    exact hn ⟨1728/(1-c),fun x => (eq_div_iff hc').mpr (ht x)⟩
  refine ⟨n,p,ArithmeticDerivation.algebraic_of_ramification hp hq hd ?_ ?_,he⟩
  · refine algebraic_coefficients_of_equivariant hP fun σ t _ => ?_
    rw [show p-q = C 1728 * b by unfold q; ring]
    rw [eval_mul,eval_C,eval_mul,eval_C,hb,hb,map_mul,map_ofNat,map_pow,arithmetic_poles hP]
  intro z hz
  have hz' : z ∉ P := fun he => hz (hP z he)
  obtain ⟨A,i,g,hg,hi,_,h₀⟩ := line_parameter U hz'
  obtain ⟨h₁,h₂⟩ := avoids hi
  refine multiplicities hg h₁ h₂ (analyticAt_id.aeval_polynomial b) (hB z hz') hp hq ?_
  filter_upwards [h₀,P.finite_toSet.isClosed.isOpen_compl.eventually_mem hz'] with t ht ht'
  rw [← ht.2]
  exact h t ht'

end
end ZilberPink.Legendre.ModularDescent
