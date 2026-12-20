import ZilberPink.HiggsScalarDerivation
import ZilberPink.LieDescentEquation

/-!
# Field derivatives of rational functions and their first complex derivatives

At an algebraic input the field derivative acts on the
coefficients alone, and therefore commutes with the
ordinary derivative of a rational function.
-/

namespace ZilberPink.ArithmeticDerivation

open Filter
open scoped Topology
noncomputable section

variable {δ : ArithmeticDerivation} {t : ℂ} {f g F G : ℂ → ℂ}

structure First (δ : ArithmeticDerivation) (f F : ℂ → ℂ) (t : ℂ) : Prop where
  smooth : DifferentiableAt ℂ f t
  variation : DifferentiableAt ℂ F t
  eval : IsAlgebraic ℚ t → δ (f t) = F t
  derivative : IsAlgebraic ℚ t → δ (deriv f t) = deriv F t

namespace First

theorem congr (h : First δ f F t) (he : g =ᶠ[𝓝 t] f) (hk : G =ᶠ[𝓝 t] F) : First δ g G t where
  smooth := h.smooth.congr_of_eventuallyEq he
  variation := h.variation.congr_of_eventuallyEq hk
  eval := by rw [he.self_of_nhds,hk.self_of_nhds]; exact h.eval
  derivative := by rw [he.deriv_eq,hk.deriv_eq]; exact h.derivative

theorem const (δ : ArithmeticDerivation) (a t : ℂ) : First δ (fun _ => a) (fun _ => δ a) t :=
  ⟨differentiableAt_const _,differentiableAt_const _,fun _ => rfl,by simp⟩

theorem variable_at (δ : ArithmeticDerivation) (t : ℂ) : First δ id (fun _ => 0) t :=
  ⟨differentiableAt_id,differentiableAt_const _,δ.kills,by simp⟩

theorem add (hf : First δ f F t) (hg : First δ g G t) : First δ (fun t => f t+g t) (fun t => F t+G t) t where
  smooth := hf.smooth.add hg.smooth
  variation := hf.variation.add hg.variation
  eval ht := by rw [map_add,hf.eval ht,hg.eval ht]
  derivative ht := by
    rw [(hf.smooth.hasDerivAt.fun_add hg.smooth.hasDerivAt).deriv,
      (hf.variation.hasDerivAt.fun_add hg.variation.hasDerivAt).deriv,map_add,hf.derivative ht,hg.derivative ht]

theorem mul (hf : First δ f F t) (hg : First δ g G t) :
    First δ (fun t => f t*g t) (fun t => F t*g t+f t*G t) t := by
  have h₁ := hf.smooth.hasDerivAt.fun_mul hg.smooth.hasDerivAt
  have h₂ := (hf.variation.hasDerivAt.fun_mul hg.smooth.hasDerivAt).fun_add
    (hf.smooth.hasDerivAt.fun_mul hg.variation.hasDerivAt)
  refine ⟨h₁.differentiableAt,h₂.differentiableAt,fun ht => ?_,fun ht => ?_⟩
  · simp only [δ.leibniz,smul_eq_mul,hf.eval ht,hg.eval ht]
    ring
  rw [h₁.deriv,h₂.deriv]
  simp only [map_add,δ.leibniz,smul_eq_mul,hf.eval ht,hg.eval ht,hf.derivative ht,hg.derivative ht]
  ring

theorem inv (hf : First δ f F t) (hn : f t ≠ 0) :
    First δ (fun t => (f t)⁻¹) (fun t => -F t/(f t)^2) t := by
  have h₁ := hf.smooth.hasDerivAt.fun_inv hn
  have h₂ := hf.variation.hasDerivAt.fun_neg.fun_div (hf.smooth.hasDerivAt.fun_pow 2) (pow_ne_zero _ hn)
  refine ⟨h₁.differentiableAt,h₂.differentiableAt,fun ht => ?_,fun ht => ?_⟩
  · simp only [δ.leibniz_inv,smul_eq_mul,hf.eval ht,div_eq_mul_inv,inv_pow]
    ring
  rw [h₁.deriv,h₂.deriv]
  simp only [δ.leibniz_div,map_neg,δ.leibniz_pow,smul_eq_mul,nsmul_eq_mul,hf.eval ht,hf.derivative ht]
  field_simp

end First

theorem exists_first_polynomial (δ : ArithmeticDerivation) (p : Polynomial ℂ) :
    ∃ q : Polynomial ℂ, ∀ t, First δ (fun z => p.eval z) (fun z => q.eval z) t := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨Polynomial.C (δ a),by simpa using First.const δ a⟩
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    exact ⟨u+v,fun t => by simpa only [Polynomial.eval_add] using (hu t).add (hv t)⟩
  | monomial n a ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨u*Polynomial.X,fun t => ?_⟩
    have hh := (hu t).mul (First.variable_at δ t)
    simpa only [pow_succ,← mul_assoc,Polynomial.eval_mul,Polynomial.eval_X,id_eq,mul_zero,add_zero] using hh

theorem exists_first_ratio (δ : ArithmeticDerivation) (p q : Polynomial ℂ) :
    ∃ s : Polynomial ℂ, ∀ t, q.eval t ≠ 0 →
      First δ (fun z => p.eval z / q.eval z) (fun z => s.eval z / (q.eval z)^2) t := by
  obtain ⟨a,ha⟩ := δ.exists_first_polynomial p
  obtain ⟨b,hb⟩ := δ.exists_first_polynomial q
  refine ⟨a*q-p*b,fun t ht => ((ha t).mul ((hb t).inv ht)).congr ?_ ?_⟩
  · exact Eventually.of_forall fun _ => div_eq_mul_inv ..
  filter_upwards [q.continuous.continuousAt.eventually_ne ht] with z hz
  simp only [Polynomial.eval_sub,Polynomial.eval_mul]
  field_simp
  ring

end
end ZilberPink.ArithmeticDerivation
