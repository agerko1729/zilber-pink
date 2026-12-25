import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The parameter on a nonarchimedean cusp disk

For an integral series with constant coefficient one, dividing
by the variable gives a bijection from the punctured open unit
disk to the complement of the closed unit disk.
-/

namespace ZilberPink.Legendre.CM.Tate.Series

open Filter IsUltrametricDist
open scoped Topology NNReal
noncomputable section

variable {K : Type*} [NormedField K]

def sum (f : ℕ → K) (u : K) : K := ∑' i, f i * u^i
def j (f : ℕ → K) (u : K) : K := sum f u / u

variable {f : ℕ → K} {u v : K}

theorem summable [CompleteSpace K] (h : ∀ i, ‖f i‖ ≤ 1) (hu : ‖u‖ < 1) :
    Summable (fun i => f i * u^i) := by
  refine (summable_geometric_of_lt_one (norm_nonneg u) hu).of_norm_bounded fun i => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (h i)

variable [IsUltrametricDist K]

private theorem pow_diff (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (i : ℕ) : ‖u^i - v^i‖ ≤ ‖u - v‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show u^(i+1)-v^(i+1) = (u^i - v^i)*u + v^i*(u-v) by ring]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans ih
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hv)

variable [CompleteSpace K] (h : ∀ i, ‖f i‖ ≤ 1)
include h

omit [CompleteSpace K] in
theorem norm_sum_le (hu : ‖u‖ < 1) : ‖sum f u‖ ≤ 1 := by
  refine norm_tsum_le_of_forall_le fun i => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (h i) (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hu.le)

omit [IsUltrametricDist K] in
theorem step (hu : ‖u‖ < 1) : sum f u = f 0 + u * sum (fun i => f (i + 1)) u := by
  unfold sum
  rw [(summable h hu).tsum_eq_zero_add, pow_zero, mul_one, ← tsum_mul_left]
  congr 1
  exact tsum_congr (fun i => by rw [pow_succ]; ring)

theorem sum_diff (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) : ‖sum f u - sum f v‖ ≤ ‖u-v‖ := by
  unfold sum
  rw [← (summable h hu).tsum_sub (summable h hv)]
  refine norm_tsum_le_of_forall_le fun i => ?_
  rw [←mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h i)).trans (pow_diff hu.le hv.le i)

variable (h₀ : f 0 = 1)
include h₀

theorem norm_sum (hu : ‖u‖ < 1) : ‖sum f u‖ = 1 := by
  have hz : sum f 0 = 1 := by
    unfold sum
    rw [tsum_eq_single 0 (fun i hi => by simp [zero_pow hi]), pow_zero, mul_one, h₀]
  have he := sum_diff (v:=0) h hu (by simp)
  rw [hz, sub_zero] at he
  have ht : ‖sum f u - 1‖ < ‖(1:K)‖ := by rw [norm_one]; exact he.trans_lt hu
  have ha := norm_add_eq_max_of_norm_ne_norm ht.ne
  rw [sub_add_cancel, max_eq_right ht.le, norm_one] at ha
  exact ha

theorem norm_j (hu : ‖u‖ < 1) : ‖j f u‖ = ‖u‖⁻¹ := by
  rw [j, norm_div, norm_sum h h₀ hu, one_div]

theorem inv_dist (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    ‖u - v‖ ≤ ‖(j f u)⁻¹ - (j f v)⁻¹‖ := by
  by_cases huv : u = v
  · subst v; simp
  have he (w : K) (hw : ‖w‖ < 1) : (j f w)⁻¹ * sum f w = w := by
    have hn : sum f w ≠ 0 := by
      intro h'
      simpa [h'] using norm_sum h h₀ hw
    rw [j, inv_div, div_mul_cancel₀ _ hn]
  let a := ((j f u)⁻¹ - (j f v)⁻¹) * sum f u
  let b := (j f v)⁻¹ * (sum f u - sum f v)
  have hab : a + b = u - v := by
    dsimp [a, b]
    rw [sub_mul, mul_sub, sub_add_sub_cancel, he u hu, he v hv]
  have hb : ‖b‖ < ‖u-v‖ := by
    rw [show b = _ * _ from rfl, norm_mul, norm_inv, norm_j h h₀ hv, inv_inv]
    exact (mul_le_mul_of_nonneg_left (sum_diff h hu hv) (norm_nonneg v)).trans_lt
      (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr huv)) hv)
  have ht := norm_add_le_max a b
  rw [hab, le_max_iff] at ht
  simpa only [a, norm_mul, norm_sum h h₀ hu, mul_one] using ht.resolve_right hb.not_ge

theorem j_inj (_hu : u ≠ 0) (hU : ‖u‖ < 1) (_hv : v ≠ 0) (hV : ‖v‖ < 1)
    (he : j f u = j f v) : u = v := by
  have ht := inv_dist h h₀ hU hV
  rw [he, sub_self, norm_zero] at ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (ht.antisymm (norm_nonneg _)))

/-- The inverse on the complement of the closed unit disk. -/
def q (f : ℕ → K) (w : K) : K := by
  classical
  exact if hw : ∃ u, u ≠ 0 ∧ ‖u‖ < 1 ∧ j f u = w then hw.choose else 0

theorem q_spec (hv : 1 < ‖v‖) : q f v ≠ 0 ∧ ‖q f v‖ < 1 ∧ j f (q f v) = v := by
  have hn : v ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hv)
  have hr : ‖v⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hv
  let S := Metric.closedBall (0 : K) ‖v⁻¹‖
  have hs (u : S) : ‖(u : K)‖ < 1 :=
    (show ‖(u : K)‖ ≤ ‖v⁻¹‖ by simpa [S, Metric.mem_closedBall] using u.property).trans_lt hr
  let _ : Nonempty S := ⟨⟨0, Metric.mem_closedBall_self (norm_nonneg _)⟩⟩
  let _ : CompleteSpace S := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  let F : S → S := fun u => ⟨v⁻¹ * sum f u, by
    dsimp only [S]
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_sum h h₀ (hs u), mul_one]⟩
  have hF : ContractingWith ‖v⁻¹‖₊ F := by
    refine ⟨hr, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    change ‖v⁻¹ * sum f (x : K) - v⁻¹ * sum f (y : K)‖ ≤ ‖v⁻¹‖ * ‖(x : K)-(y : K)‖
    rw [←mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (sum_diff h (hs x) (hs y)) (norm_nonneg _)
  let u := ContractingWith.fixedPoint F hF
  have he : v⁻¹ * sum f (u : K) = (u : K) :=
    congrArg Subtype.val hF.fixedPoint_isFixedPt
  have hu : (u : K) ≠ 0 := by
    rw [←he]
    exact mul_ne_zero (inv_ne_zero hn) (norm_pos_iff.mp (by rw [norm_sum h h₀ (hs u)]; exact zero_lt_one))
  have hex : ∃ w, w ≠ 0 ∧ ‖w‖ < 1 ∧ j f w = v := by
    refine ⟨u, hu, hs u, (div_eq_iff hu).mpr ?_⟩
    exact (inv_mul_eq_iff_eq_mul₀ hn).mp he
  unfold q
  rw [dif_pos hex]
  exact hex.choose_spec

theorem q_continuousAt (hv : 1 < ‖v‖) : ContinuousAt (q f) v := by
  have hn : v ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hv)
  have ht : ContinuousAt (fun w : K => w⁻¹) v := continuousAt_inv₀ hn
  have close : ∀ᶠ u in 𝓝 v, 1 < ‖u‖ := (isOpen_lt continuous_const continuous_norm).mem_nhds hv
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [close, Metric.tendsto_nhds.mp ht ε hε] with u hu he
  obtain ⟨-, hU, eU⟩ := q_spec h h₀ hu
  obtain ⟨-, hV, eV⟩ := q_spec h h₀ hv
  have hi := inv_dist h h₀ hU hV
  rw [eU, eV, ←dist_eq_norm, ←dist_eq_norm] at hi
  exact hi.trans_lt he

end
end ZilberPink.Legendre.CM.Tate.Series
