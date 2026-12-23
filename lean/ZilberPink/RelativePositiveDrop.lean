import ZilberPink.RectangleResidual
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Trapping a tail integral difference between two strict tail probabilities
-/

/-!
## Oriented excess at any real threshold and its reflection identity
-/

namespace ZilberPink.Transport.Law

open Function Set Filter
open scoped Topology
noncomputable section

open MeasureTheory

variable (P : Law)

theorem identity_integrable : Integrable (fun x : ℝ => x) P.μ := by
  refine (P.residual_integrable (le_refl 0)).mono' (by fun_prop) ?_
  exact Eventually.of_forall fun x => by simp [residual]

def excess (b : Bool) (s x : ℝ) := max ((if b then -x else x) - s) 0

theorem excess_integrable (b : Bool) (s : ℝ) : Integrable (excess b s) P.μ := by
  refine (P.identity_integrable.abs.add (integrable_const |s|)).mono' ?_ ?_
  · unfold excess; cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  filter_upwards [] with x
  unfold excess
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  change max _ _ ≤ |x|+|s|
  refine max_le ?_ (by positivity)
  split_ifs <;> linarith only [le_abs_self x,neg_le_abs x,neg_le_abs s]

def mean := ∫ x : ℝ, x ∂P.μ

theorem test_reverse (s : ℝ) : P.test false s - P.test true (-s) = P.mean - s := by
  change (∫ x, excess false s x ∂P.μ) - (∫ x, excess true (-s) x ∂P.μ) = _
  rw [← integral_sub (P.excess_integrable _ _) (P.excess_integrable _ _)]
  have he (x : ℝ) : excess false s x - excess true (-s) x = x - s := by
    change max (x-s) 0 - max (-x- -s) 0 = _
    rcases le_total x s with h|h
    · rw [max_eq_right (by linarith),max_eq_left (by linarith)]; ring
    rw [max_eq_left (by linarith),max_eq_right (by linarith)]; ring
  simp_rw [he]
  rw [integral_sub P.identity_integrable (integrable_const s)]
  simp [mean]

end
end ZilberPink.Transport.Law

/-! ## Bounds by strict tail probabilities -/

namespace ZilberPink.Transport.Law

open Function Set Filter
open scoped Topology
noncomputable section

open MeasureTheory

variable (P : Law) {s t : ℝ}

private theorem drop_point (h : s ≤ t) (x : ℝ) :
    (Ioi t).indicator (fun _ => t-s) x ≤ excess false s x - excess false t x ∧
    excess false s x - excess false t x ≤ (Ioi s).indicator (fun _ => t-s) x := by
  change _ ≤ max (x-s) 0 - max (x-t) 0 ∧ max (x-s) 0 - max (x-t) 0 ≤ _
  by_cases ht : t < x
  · have hs := h.trans_lt ht
    rw [indicator_of_mem (mem_Ioi.mpr ht),indicator_of_mem (mem_Ioi.mpr hs),
      max_eq_left (by linarith),max_eq_left (by linarith)]
    constructor <;> linarith
  rw [indicator_of_notMem (show x ∉ Ioi t from ht),max_eq_right (show x-t ≤ 0 by linarith),sub_zero]
  by_cases hs : s < x
  · rw [indicator_of_mem (mem_Ioi.mpr hs),max_eq_left (by linarith)]
    constructor <;> linarith
  rw [indicator_of_notMem (show x ∉ Ioi s from hs),max_eq_right (by linarith)]
  exact ⟨le_rfl,le_rfl⟩

theorem test_drop (h : s ≤ t) :
    P.μ.real (Ioi t) * (t-s) ≤ P.test false s - P.test false t ∧
    P.test false s - P.test false t ≤ P.μ.real (Ioi s) * (t-s) := by
  have hf (a : ℝ) : Integrable ((Ioi a).indicator (fun _ => t-s)) P.μ :=
    (integrable_const _).indicator measurableSet_Ioi
  have hg : Integrable (fun x => excess false s x - excess false t x) P.μ :=
    (P.excess_integrable false s).sub (P.excess_integrable false t)
  have h₁ := integral_mono (hf t) hg (fun x => (drop_point h x).1)
  have h₂ := integral_mono hg (hf s) (fun x => (drop_point h x).2)
  rw [integral_indicator measurableSet_Ioi,setIntegral_const,smul_eq_mul,
    integral_sub (P.excess_integrable _ _) (P.excess_integrable _ _)] at h₁ h₂
  exact ⟨h₁,h₂⟩

end
end ZilberPink.Transport.Law
