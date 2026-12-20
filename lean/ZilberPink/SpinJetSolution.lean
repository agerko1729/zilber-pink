import ZilberPink.SpinJetMatrix
import ZilberPink.ModularDescentContinue

/-!
# Differentiating the Taylor jets of a linear differential equation
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Infinitesimal
variable {r : ℕ} {δ : ArithmeticDerivation} {x : ℂ} {A B F : ℂ → Mat r}

def discrepancy (δ : ArithmeticDerivation) (F B : ℂ → Mat r) (t : ℂ) : Mat r :=
  (F t)⁻¹ * (arithVel δ F t - B t * F t)

def transportJet (F B : ℂ → Mat r) (T : Mat r) (t : ℂ) := B t * F t + F t * T

theorem analytic_of_solves {D : ℂ → Mat r} (h : ∀ᶠ t in 𝓝 x, SolvesAt A D B t) :
    AnalyticAt ℂ B x := by
  obtain ⟨s,hs,hu⟩ := Metric.mem_nhds_iff.mp h
  exact (show DifferentiableOn ℂ B (Metric.ball x s) from fun _ ht =>
    (hu ht).differentiableAt.differentiableWithinAt).analyticAt (Metric.ball_mem_nhds _ hs)

theorem motion_of_solution (hA : ∀ n, Motion δ n x A (arithVel δ A))
    (hB : ∀ᶠ t in 𝓝 x, SolvesAt A (arithVel δ A) B t)
    (hF : ∀ᶠ t in 𝓝 x, LinearAt A F t) (hd : (F x).det ≠ 0) (n : ℕ) :
    Motion δ n x F (transportJet F B (discrepancy δ F B x)) := by
  let T := discrepancy δ F B x
  let U := transportJet F B T
  have ha := analytic_of_linear hF
  have hu : AnalyticAt ℂ U x := ((analytic_of_solves hB).mul ha).add (ha.mul analyticAt_const)
  have he : U x = arithVel δ F x := by
    unfold U transportJet T discrepancy
    rw [←mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mul]
    abel
  have hv : ∀ᶠ t in 𝓝 x, HasDerivAt U (arithVel δ A t * F t + A t * U t) t := by
    filter_upwards [hB,hF] with t hb hf
    refine ((hb.mul hf).add (hf.mul_const T)).congr_deriv ?_
    unfold U transportJet
    noncomm_ring
  change Motion δ n x F U
  induction n with
  | zero => exact fun i j => Drift.init (LogDegree.analytic_entry ha i j) (LogDegree.analytic_entry hu i j)
  | succ n ih =>
    intro i j
    refine Drift.succ (ih i j).left (ih i j).right ?_ ?_
    · rw [he,deriv_matrix_entry ha.differentiableAt]
      change _ = δ (F x i j) - δ x * deriv F x i j + δ x * deriv F x i j
      exact (sub_add_cancel ..).symm
    refine ((hA n).mul ih i j).congr ?_ ?_
    · filter_upwards [hF] with t ht
      exact ((LogDegree.entry i j).hasFDerivAt.comp_hasDerivAt t ht).deriv.symm
    filter_upwards [hv] with t ht
    exact ((LogDegree.entry i j).hasFDerivAt.comp_hasDerivAt t ht).deriv.symm

end
end ZilberPink.Fuchsian.SpinSquare
