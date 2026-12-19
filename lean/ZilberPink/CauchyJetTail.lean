import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecificLimits.Normed

namespace ZilberPink.CauchyJet

open Set Function Filter
open scoped Topology
noncomputable section


open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def coefficient (f : ℂ → E) (j : ℕ) : E := (j.factorial:ℂ)⁻¹ • iteratedDeriv j f 0

def partialSum (f : ℂ → E) (n : ℕ) (t : ℂ) := ∑ i ∈ Finset.range n, t^i • coefficient f i

theorem analytic_partialSum (f : ℂ → E) (n : ℕ) (t : ℂ) : AnalyticAt ℂ (partialSum f n) t :=
  Finset.analyticAt_fun_sum _ fun i _ => (analyticAt_id.pow i).smul analyticAt_const

structure DiskBound (f : ℂ → E) (r M : ℝ) : Prop where
  pos : 0 < r
  analytic : ∀ z, ‖z‖ ≤ r → AnalyticAt ℂ f z
  bound : ∀ z, ‖z‖ ≤ r → ‖f z‖ ≤ M

namespace DiskBound

variable [CompleteSpace E] {f : ℂ → E} {r M : ℝ} (h : DiskBound f r M)
include h

omit [CompleteSpace E] in
theorem nonneg : 0 ≤ M := (norm_nonneg (f 0)).trans (h.bound 0 (by simpa using h.pos.le))

omit [CompleteSpace E] in
theorem diff : DiffContOnCl ℂ f (ball 0 r) := by
  constructor
  · intro z hz
    exact (h.analytic z (mem_ball_zero_iff.mp hz).le).differentiableAt.differentiableWithinAt
  intro z hz
  exact (h.analytic z (mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hz))).continuousAt.continuousWithinAt

theorem coefficient_le (k : ℕ) : ‖coefficient f k‖ ≤ M / r^k := by
  have ht := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k h.pos h.diff
    (fun z hz => h.bound z (mem_sphere_zero_iff_norm.mp hz).le)
  have hk : (0:ℝ) < k.factorial := by positivity
  rw [coefficient,norm_smul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ hk]
  simpa only [mul_div_assoc] using ht

theorem hasSum {z : ℂ} (hz : ‖z‖ < r) : HasSum (fun i => z^i • coefficient f i) (f z) := by
  have hh := Complex.hasSum_taylorSeries_on_ball h.diff.1 (mem_ball_zero_iff.mpr hz)
  simpa only [sub_zero,coefficient,smul_smul,mul_comm] using hh

theorem term_le (z : ℂ) (n : ℕ) : ‖z^n • coefficient f n‖ ≤ M * (‖z‖/r)^n := by
  rw [norm_smul,norm_pow,div_pow]
  calc
    _ ≤ ‖z‖^n * (M/r^n) := mul_le_mul_of_nonneg_left (h.coefficient_le n) (by positivity)
    _ = _ := by ring

/-- Cauchy's estimate on the outer disk, summed as a geometric series
on the inner half disk. The Banach space is arbitrary. -/
theorem tail {z : ℂ} (hz : ‖z‖ ≤ r/2) (l : ℕ) :
    ‖f z - partialSum f l z‖ ≤ 2*M*(1/2:ℝ)^l := by
  have hr := h.pos
  have he := h.hasSum (show ‖z‖ < r by linarith)
  have ht : HasSum (fun i => z^(i+l) • coefficient f (i+l)) (f z - partialSum f l z) :=
    (hasSum_nat_add_iff' l).mpr he
  have hs : HasSum (fun i : ℕ => M * (1/2:ℝ)^(i+l)) (2*M*(1/2:ℝ)^l) := by
    simpa only [pow_add,mul_left_comm,mul_assoc,mul_comm] using hasSum_geometric_two.mul_left (M*(1/2:ℝ)^l)
  refine ht.norm_le_of_bounded hs fun i => (h.term_le _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hr).mpr (by linarith)) _) h.nonneg

end DiskBound
end
end ZilberPink.CauchyJet
