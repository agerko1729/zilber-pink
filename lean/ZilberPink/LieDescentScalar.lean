import ZilberPink.ACXGauge
import ZilberPink.ArithmeticAutomorphism

/-!
# Arithmetic conjugation of rational functions

Differentiate the quotient of two polynomials. The argument
does not differentiate a field automorphism of ℂ.
-/

namespace ZilberPink.Fuchsian

open Filter
open scoped Topology

variable {P : Finset ℂ}

theorem off_arithmetic (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (σ : ArithmeticAut) {z : ℂ} (hz : z ∉ P) :
    σ z ∉ P := by
  intro hn
  exact hz (σ.injective (σ.fix (hp _ hn)) ▸ hn)

theorem arithmetic_poles (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (σ : ArithmeticAut) (z : ℂ) :
    σ (poles P z) = poles P (σ z) := by
  simp only [poles,map_prod,map_sub]
  exact Finset.prod_congr rfl fun t ht => by rw [σ.fix (hp t ht)]

noncomputable def polePolynomial (P : Finset ℂ) : Polynomial ℂ :=
  ∏ t ∈ P, (Polynomial.X - Polynomial.C t)

theorem eval_polePolynomial (P : Finset ℂ) (z : ℂ) : (polePolynomial P).eval z = poles P z := by
  change Polynomial.evalRingHom z (polePolynomial P) = _
  simp [polePolynomial,poles]

private theorem eval_conjugate (σ : ArithmeticAut) (p : Polynomial ℂ) (z : ℂ) :
    (p.map σ.toRingHom).eval (σ z) = σ (p.eval z) :=
  Polynomial.eval_map_apply (p := p) σ.toRingHom z

theorem conjugate_derivative (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (σ : ArithmeticAut)
    {f : ℂ → ℂ} {a b : Polynomial ℂ} (he : ∀ t ∉ P, f t = a.eval t / b.eval t)
    {x v : ℂ} (hx : x ∉ P) (hb : b.eval x ≠ 0) (hf : HasDerivAt f v x) :
    HasDerivAt (fun z => σ (f (σ.symm z))) (σ v) (σ x) := by
  have h₁ : f =ᶠ[𝓝 x] fun t => a.eval t / b.eval t := by
    filter_upwards [P.finite_toSet.isClosed.isOpen_compl.mem_nhds hx] with t ht
    exact he t ht
  have hv := hf.unique (((a.hasDerivAt x).div (b.hasDerivAt x) hb).congr_of_eventuallyEq h₁)
  have h₂ : (fun z => σ (f (σ.symm z))) =ᶠ[𝓝 (σ x)]
      fun z => (a.map σ.toRingHom).eval z / (b.map σ.toRingHom).eval z := by
    filter_upwards [P.finite_toSet.isClosed.isOpen_compl.mem_nhds (off_arithmetic hp σ hx)] with t ht
    rw [he _ (off_arithmetic hp σ.symm ht),map_div₀,← eval_conjugate,← eval_conjugate,σ.apply_symm_apply]
  have hb' : (b.map σ.toRingHom).eval (σ x) ≠ 0 := by rw [eval_conjugate]; exact (map_ne_zero σ).mpr hb
  apply ((((a.map σ.toRingHom).hasDerivAt _).div ((b.map σ.toRingHom).hasDerivAt _) hb').congr_of_eventuallyEq h₂).congr_deriv
  simp only [hv,Polynomial.derivative_map,eval_conjugate,map_div₀,map_sub,map_mul,map_pow]

theorem algebraic_coefficients_of_equivariant (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    {q : Polynomial ℂ} (h : ∀ (σ : ArithmeticAut) t, t ∉ P → q.eval (σ t) = σ (q.eval t)) (k : ℕ) :
    IsAlgebraic ℚ (q.coeff k) := by
  apply algebraic_of_finite_orbit
  apply (Set.finite_singleton (q.coeff k)).subset
  rintro _ ⟨σ,rfl⟩
  have he : q.map σ.toRingHom = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply P.finite_toSet.infinite_compl.mono
    intro z hz
    have ht := (eval_conjugate σ q (σ.symm z)).trans (h σ _ (off_arithmetic hp σ.symm hz)).symm
    simpa only [Set.mem_setOf_eq,σ.apply_symm_apply] using ht
  change σ (q.coeff k) = q.coeff k
  exact (Polynomial.coeff_map _ _).symm.trans (congrArg (fun p : Polynomial ℂ => p.coeff k) he)

end ZilberPink.Fuchsian
