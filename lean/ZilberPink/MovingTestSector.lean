import ZilberPink.MovingTestApproximate
import ZilberPink.ACDError

/-!
# Weight descent with a moving limiting filtration

This extends the estimate in `ACDUniform` to limiting subspaces
of fixed projected ranks. Polynomial growth and a linear
error in the punctured disk parameter still suffice.
-/

namespace ZilberPink.Coordinates.WeightDescent.Model

open Set Filter LogPolynomial
open scoped Topology

variable {I α : Type} [Fintype I] (D : Model I) {l : Filter α} {t z : α → ℂ}
    {F A : α → (Space I →L[ℂ] Space I)} {T : Space I →L[ℂ] Space I}

theorem finite_moving_sector (m n : ℕ) (C M : ℝ) (hA : Tendsto A l (𝓝 T))
    (hker : ∀ j ≤ D.d, ∀ w, D.P j (T w) = 0)
    (hr : ∀ᶠ x in l, ∀ j ≤ D.d, D.projectedRank (A x) j ≤ D.projectedRank T j)
    (hf : ∀ᶠ x in l, ‖F x - A x‖ ≤ M * ‖t x‖)
    (h : Growth l t z) (hz : Tendsto (fun x => (z x).im) l atTop) :
    ∃ U : Finset (Space I), ∀ᶠ x in l, ∀ u ∈ D.W, Integral u → ‖D.J 0 u‖ ≤ C →
      ‖u‖ ≤ C * (1+‖z x‖)^n → F x (D.flow m (z x) u) = D.flow m (z x) u →
      u ∈ U ∧ D.N u = 0 ∧ D.P D.d u = 0 := by
  classical
  obtain ⟨B,U,hU⟩ := D.finite_near_moving T m C hker
  let S := fun x (u : Space I) => u ∈ D.W ∧ Integral u ∧ ‖D.J 0 u‖ ≤ C ∧
    ‖u‖ ≤ C * (1+‖z x‖)^n ∧ F x (D.flow m (z x) u) = D.flow m (z x) u ∧ ¬ (u ∈ U ∧ D.N u = 0 ∧ D.P D.d u = 0)
  let a := fun x => if h : ∃ u, S x u then h.choose else 0
  have ha (x : α) (hx : ∃ u, S x u) : S x (a x) := by
    simp only [a,dif_pos hx]
    exact hx.choose_spec
  have hb : ∀ᶠ x in l, ‖a x‖ ≤ (|C| * 2^n) * ‖z x‖^n := by
    filter_upwards [h.large.eventually (eventually_ge_atTop 1)] with x hx
    by_cases hy : ∃ u, S x u
    · refine (ha x hy).2.2.2.1.trans ?_
      rw [mul_assoc,← mul_pow]
      exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by linarith only [hx]) n)
        (by positivity) (abs_nonneg _)
    rw [show a x = 0 from dif_neg hy,norm_zero]
    positivity
  let w := fun x => D.flow m (z x) (a x)
  have ht : Tendsto (fun x => M * ‖t x • w x‖) l (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using (D.flow_small m h hb).norm.const_mul M
  refine ⟨U,?_⟩
  filter_upwards [hz.eventually (eventually_ge_atTop B),hr,hf,(hA.prodMk_nhds ht).eventually hU]
    with x hx hr hf hp u hu hi hb hn he
  by_contra hbad
  obtain ⟨hw,hi,hb,_,he,hh⟩ := ha x ⟨u,hu,hi,hb,hn,he,hbad⟩
  apply hh
  refine hp hr (z x) (a x) (w x) hx hw hi hb ?_
  change ‖w x - A x (w x)‖ ≤ M * ‖t x • w x‖
  change F x (w x) = w x at he
  have hdiff := ((F x - A x).le_opNorm (w x)).trans (mul_le_mul_of_nonneg_right hf (norm_nonneg _))
  rw [ContinuousLinearMap.sub_apply,he,mul_assoc,← norm_smul] at hdiff
  exact hdiff

end ZilberPink.Coordinates.WeightDescent.Model
