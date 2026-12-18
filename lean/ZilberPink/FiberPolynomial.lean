import ZilberPink.FiberInterpolation
import ZilberPink.FiniteProjection

/-!
# Homogeneous polynomials for generic finite fibers

Dilation by a nonzero scalar preserves generic neighborhoods.
Once the interpolated polynomial is monic, its degree gives
the generic fiber cardinality. The resulting homogeneity
identity extends to the whole coordinate space.
-/

namespace ZilberPink.ComplexGerms

open Filter Set Coordinates
open scoped Topology

variable {d : ℕ}

theorem generic_smul (x : Vec d) {a : ℂ} (ha : a ≠ 0) :
    Tendsto (fun y => a • y) (generic x) (generic (a • x)) := by
  rintro S ⟨f, hf, hn, he⟩
  have h : AnalyticAt ℂ (fun y => a • y) x := analyticAt_const.fun_smul analyticAt_id
  refine ⟨fun y => f (a • y), hf.comp_of_eq h rfl, ?_, h.continuousAt.eventually he⟩
  by_contra! hz
  have ht : Tendsto (fun y : Vec d => a⁻¹ • y) (𝓝 (a • x)) (𝓝 x) := by
    have hc : Continuous (fun y : Vec d => a⁻¹ • y) := by fun_prop
    simpa [smul_smul, ha] using hc.tendsto (a • x)
  obtain ⟨y, hy, hh⟩ := (hn.and_eventually (ht.eventually hz)).exists
  exact hy (by simpa [smul_smul, ha] using hh)

private theorem eq_of_generic {f g : Vec d → ℂ} (hf : ∀ y, AnalyticAt ℂ f y)
    (hg : ∀ y, AnalyticAt ℂ g y) {x : Vec d} (he : f =ᶠ[generic x] g) (y : Vec d) :
    f y = g y := by
  obtain ⟨u, hu⟩ := (eventually_nhds_of_generic he).exists
  have ha : AnalyticOnNhd ℂ f univ := fun t _ => hf t
  exact ha.eqOn_of_preconnected_of_eventuallyEq (fun t _ => hg t)
    isPreconnected_univ (mem_univ u) hu (mem_univ y)

private theorem monic_of_generic {q : Polynomial (MvPolynomial (Fin d) ℂ)} {x : Vec d}
    (h : ∀ᶠ y in generic x, (q.map (MvPolynomial.eval y)).Monic) : q.Monic := by
  have hn : q ≠ 0 := by
    obtain ⟨y, hy⟩ := h.exists
    exact fun he => hy.ne_zero (by rw [he, Polynomial.map_zero])
  let f := fun y => MvPolynomial.eval y q.leadingCoeff
  have ha (y) : AnalyticAt ℂ f y :=
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) _
  have hne : ∀ᶠ y in generic x, f y ≠ 0 :=
    ⟨f, ha x, PrimeChart.frequently_eval_ne (Polynomial.leadingCoeff_ne_zero.mpr hn) x,
      .of_forall (fun _ h => h)⟩
  have he : f =ᶠ[generic x] (fun _ => 1) := by
    filter_upwards [h, hne] with y hy hn
    exact (Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hn).symm.trans hy.leadingCoeff
  apply MvPolynomial.funext
  intro y
  rw [map_one]
  exact eq_of_generic ha (fun _ => analyticAt_const) he y

private theorem analytic_at_node (q : Polynomial (MvPolynomial (Fin d) ℂ)) (w : ℂ) (x : Vec d) :
    AnalyticAt ℂ (fun y => q.eval₂ (MvPolynomial.eval y) w) x := by
  simp only [Polynomial.eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    (AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) (q.coeff i)).fun_mul analyticAt_const

/-- The generic nodal products assemble into one monic
polynomial. Homogeneity is exact at every parameter, even
where agreement with the fiber product is only generic. -/
theorem fiber_polynomial (L : Vec d → Finset ℂ)
    (ha : ∀ x ≠ 0, ∀ᶠ y in generic x, ∀ w : ℂ, AnalyticAt ℂ
      (fun v : Vec d × ℂ => ∏ z ∈ L v.1, (v.2 - z)) (y, w))
    (hn : ∃ N, ∀ x ≠ 0, (L x).card ≤ N)
    (hc : ∃ C : ℝ, ∀ x ≠ 0, ∀ z ∈ L x, ‖z‖ ≤ C * ‖x‖)
    (hl : ∀ x ≠ 0, ∀ a : ℂ, a ≠ 0 → L (a • x) = (L x).image (fun z => a * z)) :
    ∃ q : Polynomial (MvPolynomial (Fin d) ℂ), q.Monic ∧
      (∀ x ≠ 0, ∀ᶠ y in generic x, ∀ w,
        q.eval₂ (MvPolynomial.eval y) w = ∏ z ∈ L y, (w - z)) ∧
      ∀ (y : Vec d) (w a : ℂ), a ≠ 0 →
        q.eval₂ (MvPolynomial.eval (a • y)) (a * w) = a ^ q.natDegree * q.eval₂ (MvPolynomial.eval y) w := by
  classical
  by_cases h : ∃ x : Vec d, x ≠ 0
  swap
  · exact ⟨1, Polynomial.monic_one, fun x hx => (h ⟨x, hx⟩).elim, by simp⟩
  obtain ⟨x, hx⟩ := h
  obtain ⟨N, hn⟩ := hn
  obtain ⟨C, hc⟩ := hc
  obtain ⟨q, hq⟩ := interpolate_fibers L ha hn hc
  have hm : q.Monic := monic_of_generic ((hq x hx).mono fun y hy => hy.symm ▸ Lagrange.nodal_monic)
  have he (x : Vec d) (hx : x ≠ 0) : ∀ᶠ y in generic x, ∀ w,
      q.eval₂ (MvPolynomial.eval y) w = ∏ z ∈ L y, (w - z) := by
    filter_upwards [hq x hx] with y hy w
    rw [Polynomial.eval₂_eq_eval_map, hy, Lagrange.eval_nodal]
    rfl
  refine ⟨q, hm, he, fun y w a ha₀ => ?_⟩
  have hf (u : Vec d) : AnalyticAt ℂ (fun t => q.eval₂ (MvPolynomial.eval (a • t)) (a * w)) u :=
    (analytic_at_node q (a * w) (a • u)).comp_of_eq (analyticAt_const.fun_smul analyticAt_id) rfl
  have hg (u : Vec d) : AnalyticAt ℂ (fun t => a ^ q.natDegree * q.eval₂ (MvPolynomial.eval t) w) u :=
    analyticAt_const.fun_mul (analytic_at_node q w u)
  refine eq_of_generic hf hg (x := x) ?_ y
  have hscale := (generic_smul x ha₀).eventually (he (a • x) (smul_ne_zero ha₀ hx))
  filter_upwards [hq x hx, he x hx, hscale, (eventually_ne_nhds hx).filter_mono generic_le_nhds]
    with t ht ht' hsc ht₀
  have hd : q.natDegree = (L t).card := by
    rw [← hm.natDegree_map (MvPolynomial.eval t), ht, Lagrange.natDegree_nodal]
  have hi : Function.Injective (fun z : ℂ => a * z) := fun _ _ h => mul_left_cancel₀ ha₀ h
  rw [hsc, ht', hl t ht₀ a ha₀, Finset.prod_image hi.injOn, hd]
  simp only [← mul_sub, Finset.prod_mul_distrib, Finset.prod_const]

end ZilberPink.ComplexGerms
