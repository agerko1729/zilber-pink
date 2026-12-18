import ZilberPink.GenericRemovable
import ZilberPink.PolynomialExtension

/-!
# Polynomial growth away from exceptional analytic germs

The generic limits of a locally bounded function analytic off exceptional
zeros form a holomorphic function. On punctured coordinate space a
polynomial bound then gives a single polynomial agreeing generically
with the original function near every nonzero point.
-/

namespace ZilberPink.ComplexGerms

open Filter Set Coordinates
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E} {f : E → ℂ}

/-- Use the limit in the generic neighborhood filter wherever it exists. -/
noncomputable def extension (f : E → ℂ) (x : E) : ℂ := limUnder (generic x) f

theorem extension_eq {g : E → ℂ} (hg : ContinuousAt g x) (he : f =ᶠ[generic x] g) :
    extension f x = g x :=
  ((hg.tendsto.mono_left generic_le_nhds).congr' he.symm).limUnder_eq

/-- Generic equality persists at all nearby centers. Thus the
holomorphic extensions agree and inherit any continuous bound. -/
theorem analytic_extension (hf : ∀ᶠ y in generic x, AnalyticAt ℂ f y)
    {b : E → ℝ} (hc : ContinuousAt b x) (hb : ∀ᶠ y in generic x, ‖f y‖ ≤ b y) :
    AnalyticAt ℂ (extension f) x ∧ f =ᶠ[generic x] extension f ∧ ‖extension f x‖ ≤ b x := by
  have ht := (hc.eventually_lt_const (lt_add_one (b x))).filter_mono generic_le_nhds
  obtain ⟨g, hg, he⟩ := removable_of_generic_bound hf ((hb.and ht).mono fun _ h => h.1.trans h.2.le)
  have hh : g =ᶠ[𝓝 x] extension f := by
    filter_upwards [hg.eventually_analyticAt, eventually_generic_near he] with y hy hey
    exact (extension_eq hy.continuousAt hey).symm
  have ha := hg.congr hh
  have hfg := he.trans (hh.filter_mono generic_le_nhds)
  refine ⟨ha, hfg, ?_⟩
  by_contra! hn
  obtain ⟨y, hy, he, hh⟩ := (hb.and (hfg.and
    ((hc.eventually_lt ha.continuousAt.norm hn).filter_mono generic_le_nhds))).exists
  exact hh.not_ge (he ▸ hy)

variable {d : ℕ}

private theorem generic_coordinate_ne_zero (i : Fin d) (x : Vec d) :
    ∀ᶠ y in generic x, y i ≠ 0 := by
  let e := fun t : Vec d => t i
  have ha : AnalyticOnNhd ℂ e univ := fun _ _ => analyticAt_pi_iff.mp analyticAt_id i
  have hn : ∃ᶠ y in 𝓝 x, e y ≠ 0 := by
    by_contra! h
    have he : e 1 = 0 := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_univ (mem_univ x) h (mem_univ 1)
    exact one_ne_zero he
  exact ⟨e, ha x (mem_univ _), hn, .of_forall fun _ h => h⟩

/-- Generic regularity and a generic polynomial bound at every
nonzero point suffice for agreement with one polynomial. -/
theorem exists_polynomial_of_generic_growth {f : Vec d → ℂ}
    (h : ∀ x ≠ 0, ∀ᶠ y in generic x, AnalyticAt ℂ f y) {C : ℝ} {N : ℕ}
    (hb : ∀ x ≠ 0, ∀ᶠ y in generic x, ‖f y‖ ≤ C * (1 + ‖y‖) ^ N) :
    ∃ p : MvPolynomial (Fin d) ℂ, ∀ x ≠ 0, ∀ᶠ y in generic x, f y = MvPolynomial.eval y p := by
  cases d with
  | zero => exact ⟨0, fun x hx => (hx (Subsingleton.elim _ _)).elim⟩
  | succ d =>
    let b := fun y : Vec (d + 1) => C * (1 + ‖y‖) ^ N
    have hc : Continuous b := by fun_prop
    have he (x) (hx : x ≠ 0) := analytic_extension (h x hx) hc.continuousAt (hb x hx)
    let q : MvPolynomial (Fin (d + 1)) ℂ := MvPolynomial.X 0
    have hq (x) (hx : MvPolynomial.eval x q ≠ 0) : x ≠ 0 := by
      intro hz
      simp [q, hz] at hx
    obtain ⟨p, hp⟩ := PrimeChart.exists_polynomial_of_growth (p := q)
      (fun x hx => (he x (hq x hx)).1) (fun x hx => (he x (hq x hx)).2.2)
    refine ⟨p, fun x hx => ?_⟩
    filter_upwards [(he x hx).2.1, generic_coordinate_ne_zero 0 x] with y hy hne
    exact hy.trans (hp y (by simpa [q] using hne))

theorem exists_polynomial_of_growth {f : Vec d → ℂ}
    (h : ∀ x ≠ 0, ∀ᶠ y in generic x, AnalyticAt ℂ f y) {C : ℝ} {N : ℕ}
    (hb : ∀ x ≠ 0, ‖f x‖ ≤ C * (1 + ‖x‖) ^ N) :
    ∃ p : MvPolynomial (Fin d) ℂ, ∀ x ≠ 0, ∀ᶠ y in generic x, f y = MvPolynomial.eval y p := by
  apply exists_polynomial_of_generic_growth h (C := C) (N := N)
  intro x hx
  exact ((eventually_ne_nhds hx).filter_mono generic_le_nhds).mono fun y hy => hb y hy

end ZilberPink.ComplexGerms
