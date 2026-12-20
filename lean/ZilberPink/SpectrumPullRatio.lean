import ZilberPink.GaugeLineMeromorphic
import ZilberPink.ConjugateBelyiPull

/-!
# Rational substitutions on punctured lines

The denominator must be nonzero on the source open.
All coefficients may be complex.
-/

namespace ZilberPink.Fuchsian

open Function Matrix Coordinates Filter Set BoundaryFamily PathCover
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P Q : Finset ℂ} {f g : ℂ → ℂ} {p : ℂ} {A : ℂ → Mat r}

structure LineSubstitution (P Q : Finset ℂ) where
  num : Polynomial ℂ
  den : Polynomial ℂ
  nonzero : ∀ z ∉ P, den.eval z ≠ 0
  values : ∀ z ∉ P, num.eval z / den.eval z ∉ Q

namespace LineSubstitution
variable (e : LineSubstitution P Q)

def value (z : ℂ) : ℂ := e.num.eval z / e.den.eval z

theorem maps : MapsTo e.value (punctured P) (punctured Q) := fun z hz => e.values z hz

theorem analytic : AnalyticOnNhd ℂ e.value (punctured P) := fun z hz =>
  (analyticAt_id.aeval_polynomial e.num).fun_div (analyticAt_id.aeval_polynomial e.den) (e.nonzero z hz)

theorem meromorphic_ratio (a b : Polynomial ℂ) (hf : MeromorphicAt f p) :
    MeromorphicAt (fun z => a.eval (f z) / b.eval (f z)) p := by
  have ha (s : Polynomial ℂ) : MeromorphicAt (fun z => s.eval (f z)) p := by
    simp_rw [Polynomial.eval_eq_sum_range]
    exact MeromorphicAt.fun_sum fun k _ => (MeromorphicAt.const _ _).mul (hf.pow k)
  exact (ha a).div (ha b)

theorem meromorphic (p : ℂ) : MeromorphicAt e.value p :=
  meromorphic_ratio _ _ (MeromorphicAt.id p)

theorem at_infinity : MeromorphicAt (fun z => e.value z⁻¹) 0 :=
  meromorphic_ratio _ _ (MeromorphicAt.id 0).inv

theorem derivative {z : ℂ} (hz : z ∉ P) : deriv e.value z =
    (e.num.derivative.eval z * e.den.eval z - e.num.eval z * e.den.derivative.eval z) /
      e.den.eval z ^ 2 :=
  ((e.num.hasDerivAt z).div (e.den.hasDerivAt z) (e.nonzero z hz)).deriv

variable (σ : ArithmeticAut)

private theorem mapped (a : Polynomial ℂ) (z : ℂ) :
    (a.map σ.toRingHom).eval (σ z) = σ (a.eval z) :=
  Polynomial.eval_map_apply σ.toRingHom z

private theorem outside (z : ℂ) : σ z ∉ P.image σ ↔ z ∉ P := by
  simp only [Finset.mem_image,σ.injective.eq_iff,exists_eq_right]

def act : LineSubstitution (P.image σ) (Q.image σ) where
  num := e.num.map σ.toRingHom
  den := e.den.map σ.toRingHom
  nonzero z hz := by
    obtain ⟨t,rfl⟩ := σ.surjective z
    rw [mapped]
    exact (map_ne_zero σ).mpr (e.nonzero _ ((outside σ t).mp hz))
  values z hz := by
    obtain ⟨t,rfl⟩ := σ.surjective z
    rw [mapped,mapped,←map_div₀,outside]
    exact e.values _ ((outside σ t).mp hz)

theorem act_value (t : ℂ) : (e.act σ).value (σ t) = σ (e.value t) := by
  simp only [value,act,mapped,map_div₀]

theorem act_derivative {t : ℂ} (ht : t ∉ P) :
    deriv (e.act σ).value (σ t) = σ (deriv e.value t) := by
  rw [(e.act σ).derivative ((outside σ t).mpr ht),e.derivative ht]
  simp only [act,Polynomial.derivative_map,mapped,map_div₀,map_sub,map_mul,map_pow]

theorem conjugate_pull : EqOn (conjugate σ (pull e.value A))
    (pull (e.act σ).value (conjugate σ A)) (punctured (P.image σ)) := by
  intro z hz
  obtain ⟨t,rfl⟩ := σ.surjective z
  rw [conjugate_apply,pull,pull,e.act_derivative σ ((outside σ t).mp hz),e.act_value,conjugate_apply]
  exact Matrix.ext fun i j => map_mul σ _ _

end LineSubstitution
end
end ZilberPink.Fuchsian
