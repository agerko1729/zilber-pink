import ZilberPink.ACDFinite
import ZilberPink.ACDError

/-!
# Finiteness in one degenerating parameter

A bound on the top quotient together with a polynomial bound
on the full vector gives a finite list of integral solutions
for the entire end, with trivial infinitesimal monodromy.
-/

namespace ZilberPink.Coordinates.WeightDescent.Model

open Set Filter LogPolynomial
open scoped Topology

variable {I α : Type} [Fintype I] (D : Model I) {l : Filter α} {t z : α → ℂ}
    {F : ℂ → (Space I →L[ℂ] Space I)}

theorem finite_in_sector (m n : ℕ) (C : ℝ) (hF : DifferentiableAt ℂ F 0)
    (hker : ∀ j ≤ D.d, (F 0).toLinearMap.ker ≤ (D.P j).ker)
    (h : Growth l t z) (hz : Tendsto (fun x => (z x).im) l atTop) :
    ∃ U : Finset (Space I), ∀ᶠ x in l, ∀ u ∈ D.W, Integral u → ‖D.J 0 u‖ ≤ C →
      ‖u‖ ≤ C * (1+‖z x‖)^n → F (t x) (D.flow m (z x) u) = 0 →
      u ∈ U ∧ D.N u = 0 ∧ D.P D.d u = 0 := by
  classical
  obtain ⟨B,ε,U,hε,hU⟩ := D.finite_approximate m C
  let S := fun x (u : Space I) => u ∈ D.W ∧ Integral u ∧ ‖D.J 0 u‖ ≤ C ∧
    ‖u‖ ≤ C * (1+‖z x‖)^n ∧ F (t x) (D.flow m (z x) u) = 0 ∧ ¬ (u ∈ U ∧ D.N u = 0 ∧ D.P D.d u = 0)
  let a := fun x => if h : ∃ u, S x u then h.choose else 0
  have ha (x : α) (hx : ∃ u, S x u) : S x (a x) := by
    simp only [a,dif_pos hx]
    exact hx.choose_spec
  have he : ∀ᶠ x in l, F (t x) (D.flow m (z x) (a x)) = 0 := by
    refine Eventually.of_forall fun x => ?_
    by_cases hx : ∃ u, S x u
    · exact (ha x hx).2.2.2.2.1
    simp [a,hx,flow]
  have hb : ∀ᶠ x in l, ‖a x‖ ≤ (|C| * 2^n) * ‖z x‖^n := by
    filter_upwards [h.large.eventually (eventually_ge_atTop 1)] with x hx
    by_cases hy : ∃ u, S x u
    · refine (ha x hy).2.2.2.1.trans ?_
      rw [mul_assoc,← mul_pow]
      exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by linarith only [hx]) n)
        (by positivity) (abs_nonneg _)
    rw [show a x = 0 from dif_neg hy,norm_zero]
    positivity
  have hp : ∀ᶠ x in l, ∀ j ∈ Finset.range (D.d+1), ‖D.P j (D.flow m (z x) (a x))‖ ≤ ε := by
    refine (eventually_all_finset _).mpr fun j hj => ?_
    have ht := D.limit_tests hF hker h hb he j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    exact (ht.eventually (Metric.ball_mem_nhds _ hε)).mono fun _ h => (by simpa using h.le)
  refine ⟨U,?_⟩
  filter_upwards [hz.eventually (eventually_ge_atTop B),hp] with x hx hp u hu hi hb hn he
  by_contra hbad
  obtain ⟨hw,hi,hb,_,_,hh⟩ := ha x ⟨u,hu,hi,hb,hn,he,hbad⟩
  exact hh (hU (z x) (a x) hx hw hi hb (fun j hj => hp j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))

end ZilberPink.Coordinates.WeightDescent.Model
