import ZilberPink.YYLaw
import Mathlib.Topology.Order.Lattice

/-!
# Midpoint approximation in a two-chain coordinate

For a relative value `x`, the join of the shifted meets has height
`max_v min(v,x-v)`. Its mean squared deficit is controlled by the
mesh spacing and the actual quadratic tail of the relative law.
-/

namespace ZilberPink.Transport
open MeasureTheory
noncomputable section

structure Mesh where
  points : Finset ℝ
  zero_mem : 0 ∈ points

namespace Mesh
variable (M : Mesh)

def Covers (L d : ℝ) : Prop := ∀ x : ℝ, |x| ≤ L → ∃ v ∈ M.points, |x - v| ≤ d

def height (x : ℝ) : ℝ := M.points.sup' ⟨0,M.zero_mem⟩ (fun v => min v (x-v))

theorem continuous_height : Continuous M.height := by
  exact Continuous.finset_sup'_apply _ (fun _ _ => continuous_const.min
    (continuous_id.sub continuous_const))

theorem deficit (x : ℝ) : 0 ≤ x/2 - M.height x ∧ x/2 - M.height x ≤ |x|/2 := by
  have hu : M.height x ≤ x/2 := by
    apply Finset.sup'_le
    intro v _
    linarith only [min_le_left v (x-v), min_le_right v (x-v)]
  have hl : min 0 (x-0) ≤ M.height x := Finset.le_sup' (fun v => min v (x-v)) M.zero_mem
  refine ⟨sub_nonneg.mpr hu, ?_⟩
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    rw [sub_zero, min_eq_left hx] at hl
    linarith
  · rw [abs_of_nonpos hx]
    rw [sub_zero, min_eq_right hx] at hl
    linarith

theorem deficit_le {L d x : ℝ} (h : M.Covers L d) (hx : |x| ≤ 2*L) :
    x/2 - M.height x ≤ d := by
  obtain ⟨v,hv,hnear⟩ := h (x/2) (by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
  have hm : min v (x-v) ≤ M.height x := Finset.le_sup' (fun u => min u (x-u)) hv
  rw [abs_le] at hnear
  have he : x/2-d ≤ min v (x-v) := le_min (by linarith) (by linarith)
  linarith

def error (P : Law) : ℝ := Real.sqrt (∫ x, (x/2-M.height x)^2 ∂P.μ)

theorem deficit_sq (x : ℝ) : (x/2 - M.height x)^2 ≤ x^2 / 4 := by
  obtain ⟨h₀,h₁⟩ := M.deficit x
  calc
    _ ≤ (|x|/2)^2 := pow_le_pow_left₀ h₀ h₁ 2
    _ = _ := by rw [div_pow, sq_abs]; norm_num

theorem error_sq_le (P : Law) {L d : ℝ} (h : M.Covers L d) :
    M.error P ^ 2 ≤ d ^ 2 + P.quadraticTail (2*L) / 4 := by
  have hf : Continuous (fun x : ℝ => (x/2-M.height x)^2) :=
    ((continuous_id.div_const 2).sub M.continuous_height).pow 2
  have hi : Integrable (fun x : ℝ => (x/2-M.height x)^2) P.μ := by
    refine (P.sq_integrable.div_const 4).mono' hf.aestronglyMeasurable ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact M.deficit_sq x
  have hc : Integrable (fun _ : ℝ => d^2) P.μ := integrable_const _
  have ht := (P.tail_integrable (2*L)).div_const 4
  have hineq := integral_mono hi (hc.add ht)
    (show ∀ x, (x/2-M.height x)^2 ≤ d^2 + (if 2*L < |x| then x^2 else 0)/4 from fun x => by
      split_ifs with hx
      · exact (M.deficit_sq x).trans (le_add_of_nonneg_left (sq_nonneg _))
      · rw [zero_div, add_zero]
        exact pow_le_pow_left₀ (M.deficit x).1 (M.deficit_le h (le_of_not_gt hx)) 2)
  rw [integral_add' hc ht, integral_const, probReal_univ, one_smul, integral_div] at hineq
  rw [error, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
  exact hineq

end Mesh
end
end ZilberPink.Transport
