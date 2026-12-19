import ZilberPink.QTOrder

/-!
# Separated points on a projected trajectory germ

Shrink the trajectory by a rational factor so that its
parameter disk has unit radius. This preserves vanishing
orders and keeps the vector field algebraic.
-/

namespace ZilberPink.Separation

open Filter Metric MvPolynomial
open scoped Topology

variable {d n : ℕ} {S T : Set (Fin d → ℂ)} {A : PolyField n} {γ : ℂ → Fin n → ℂ}

private theorem scale_tendsto (s : ℂ) : Tendsto (fun z => s*z) (𝓝 0) (𝓝 0) := by
  simpa using (hasDerivAt_const_mul (x := (0 : ℂ)) s).continuousAt.tendsto

theorem Follows.scale (h : Follows γ A) (s : ℂ) :
    Follows (fun z => γ (s*z)) (fun i => C s * A i) := by
  refine ⟨h.1.comp_of_eq (analyticAt_const.mul analyticAt_id) (by simp),?_⟩
  filter_upwards [(scale_tendsto s).eventually h.1.eventually_analyticAt,
    (scale_tendsto s).eventually h.2] with z hz he i
  have hd := (analyticAt_pi_iff.mp hz i).differentiableAt.hasDerivAt
  have hf := (hd.comp z (hasDerivAt_const_mul s)).deriv
  rw [he i] at hf
  simpa only [Function.comp_def,map_mul,eval_C,mul_comm] using hf

theorem TestOrderBound.scale {u : ℂ → Fin d → ℂ} (h : TestOrderBound S u) {s : ℂ} (hs : s ≠ 0) :
    TestOrderBound S (fun z => u (s*z)) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b,?_⟩
  filter_upwards [hb] with k hk p hp hn
  have ha : AnalyticAt ℂ (fun z : ℂ => s*z) 0 := analyticAt_const.mul analyticAt_id
  have he := analyticOrderAt_comp_of_deriv_ne_zero (f := fun z => eval (u z) p)
    ha (by rw [deriv_const_mul_id]; exact hs)
  simp only [Function.comp_def,mul_zero] at he
  rw [he]
  exact hk p hp hn

theorem Follows.closure_separatedOn_of_order (h : Follows γ A)
    (hA : ∀ i j, IsAlgebraic ℚ ((A i).coeff j)) (hx : ∀ i, IsAlgebraic ℚ (γ 0 i))
    (e : Fin d → Fin n) (ho : TestOrderBound S (fun z => γ z ∘ e))
    (hs : ∀ᶠ z in 𝓝 0, γ z ∘ e ∈ S) (ht : ∀ᶠ z in 𝓝 0, γ z ∘ e ∈ T) :
    (γ 0 ∘ e) ∈ closure {x ∈ T | SeparatedOn S x} := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp h.1.eventually_analyticAt
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hr
  let s : ℂ := q
  have hnorm : ‖s‖ = (q : ℝ) := by rw [show s = (q : ℂ) from rfl,Complex.norm_ratCast,abs_of_pos hq]
  have hn : s ≠ 0 := norm_pos_iff.mp (hnorm.symm ▸ hq)
  have hpoly : ∀ i j, IsAlgebraic ℚ ((C s * A i).coeff j) := by
    intro i j
    rw [coeff_C_mul]
    exact (isAlgebraic_rat ℚ q).mul (hA i j)
  have hj := (h.scale s).testJetBound hpoly (by simpa using hx) e (ho.scale hn)
  have ha : AnalyticOnNhd ℂ (fun z => γ (s*z) ∘ e) (closedBall 0 1) := by
    intro z hz
    have hy : s*z ∈ ball 0 r := by
      rw [mem_ball_zero_iff,norm_mul,hnorm]
      exact (mul_le_of_le_one_right hq.le (mem_closedBall_zero_iff.mp hz)).trans_lt hq'
    have hg : AnalyticAt ℂ γ (s*z) := hb hy
    exact analyticAt_pi_iff.mpr fun i =>
      (analyticAt_pi_iff.mp hg (e i)).comp_of_eq (analyticAt_const.mul analyticAt_id) rfl
  simpa only [mul_zero] using closure_separatedOn_of_arc ha ((scale_tendsto s).eventually hs)
    hj ((scale_tendsto s).eventually ht)

/-- A projected trajectory of a polynomial vector field over
the algebraic numbers, through an algebraic point, suffices if
it has a polynomial multiplicity bound and its projected germ
is dense over the algebraic numbers in the target locus. -/
theorem Follows.closure_separatedOn (h : Follows γ A)
    (hA : ∀ i j, IsAlgebraic ℚ ((A i).coeff j)) (hx : ∀ i, IsAlgebraic ℚ (γ 0 i))
    (e : Fin d → Fin n) (hm : MultiplicityBound γ) (he : GermDense S (fun z => γ z ∘ e))
    (hs : ∀ᶠ z in 𝓝 0, γ z ∘ e ∈ S) (ht : ∀ᶠ z in 𝓝 0, γ z ∘ e ∈ T) :
    (γ 0 ∘ e) ∈ closure {x ∈ T | SeparatedOn S x} :=
  h.closure_separatedOn_of_order hA hx e (hm.testOrderBound e he) hs ht

end ZilberPink.Separation
