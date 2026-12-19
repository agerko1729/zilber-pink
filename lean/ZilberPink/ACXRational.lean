import ZilberPink.ACXClearing
import ZilberPink.PolynomialExtension

/-!
# Rationality of a single-valued section of moderate growth

Every continuous linear coordinate has a polynomial numerator.
The common denominator is a power of the product defining the
deleted points of the line.
-/

namespace ZilberPink.Fuchsian

open Set Coordinates

variable {P : Finset ℂ}

/-- A polynomial bound without poles gives a polynomial numerator directly. -/
theorem polynomial_on_line {g : ℂ → ℂ} {C : ℝ} {M : ℕ} (hC : 0 ≤ C)
    (ha : ∀ z ∉ P, AnalyticAt ℂ g z) (hb : ∀ z ∉ P, ‖g z‖ ≤ C * (1+‖z‖)^M) :
    ∃ q : Polynomial ℂ, ∀ z ∉ P, g z = q.eval z := by
  let p : PrimeChart.Pol 1 := ∏ z ∈ P, (MvPolynomial.X 0 - MvPolynomial.C z)
  have he (x : Vec 1) : MvPolynomial.eval x p ≠ 0 ↔ x 0 ∉ P := by
    simpa only [p,map_prod,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,poles] using
      poles_ne_zero P (x 0)
  obtain ⟨q,hq⟩ := PrimeChart.exists_polynomial_of_growth (p := p) (f := fun x => g (x 0))
    (fun x hx => (ha _ ((he x).mp hx)).comp_of_eq
      ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 1)).analyticAt x) rfl)
    (C := C) (N := M) (fun x hx => (hb _ ((he x).mp hx)).trans (by gcongr; exact norm_le_pi_norm x 0))
  refine ⟨MvPolynomial.eval₂ Polynomial.C (fun _ => Polynomial.X) q,fun z hz => ?_⟩
  change g z = Polynomial.evalRingHom z (MvPolynomial.eval₂ _ _ q)
  rw [MvPolynomial.eval₂_comp_left]
  have hc : (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id _ := by ext; simp
  have ht : (Polynomial.evalRingHom z) ∘ (fun _ : Fin 1 => Polynomial.X) = (fun _ => z) := by
    funext i
    simp
  rw [hc,ht]
  exact hq (fun _ => z) ((he _).mpr hz)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E}

theorem rational_of_power_bounds (ha : ∀ z ∉ P, AnalyticAt ℂ f z)
    (hl : ∀ z ∈ P, PowerBoundAt f z) (hi : PowerBoundInfinity f) :
    ∃ N : ℕ, ∀ L : E →L[ℂ] ℂ, ∃ q : Polynomial ℂ, ∀ z ∉ P,
      L (f z) = q.eval z / poles P z ^ N := by
  obtain ⟨N,M,C,hC,h⟩ := cleared_bound (fun z hz => (ha z hz).continuousAt) hl hi
  refine ⟨N,fun L => ?_⟩
  let g := fun z => poles P z ^ N * L (f z)
  have hg (z) (hz : z ∉ P) : AnalyticAt ℂ g z :=
    ((analyticAt_poles P z).pow N).mul ((L.analyticAt _).comp (ha z hz))
  have hb (z) (hz : z ∉ P) : ‖g z‖ ≤ (‖L‖ * C) * (1+‖z‖)^M := by
    unfold g
    rw [norm_mul,norm_pow,mul_assoc]
    calc
      _ ≤ ‖poles P z‖ ^ N * (‖L‖ * ‖f z‖) := mul_le_mul_of_nonneg_left (L.le_opNorm _) (by positivity)
      _ = ‖L‖ * (‖poles P z‖ ^ N * ‖f z‖) := mul_left_comm ..
      _ ≤ _ := mul_le_mul_of_nonneg_left (h z hz) (norm_nonneg _)
  obtain ⟨q,hq⟩ := polynomial_on_line (mul_nonneg (norm_nonneg _) hC) hg hb
  exact ⟨q,fun z hz => (eq_div_iff (pow_ne_zero _ ((poles_ne_zero P z).mpr hz))).mpr
    ((mul_comm _ _).trans (hq z hz))⟩

theorem rational_of_log_bounds (ha : ∀ z ∉ P, AnalyticAt ℂ f z)
    (hl : ∀ z ∈ P, LogBoundAt f z) (hi : LogBoundInfinity f) :
    ∃ N : ℕ, ∀ L : E →L[ℂ] ℂ, ∃ q : Polynomial ℂ, ∀ z ∉ P,
      L (f z) = q.eval z / poles P z ^ N :=
  rational_of_power_bounds ha (fun z hz => (hl z hz).power_bound) hi.power_bound

end ZilberPink.Fuchsian
