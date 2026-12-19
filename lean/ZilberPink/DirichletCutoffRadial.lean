import ZilberPink.DirichletCutoffCost
import ZilberPink.DirichletCutoffStep

/-!
# A cutoff with Dirichlet energy at most a constant divided by its log-width
-/

namespace ZilberPink.Energy.Dirichlet

open Function Set Filter
open MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace LogCutoff

theorem step_cost :
    ∃ C : ℝ, ∀ a b : ℝ, a < b → Cost (step a b) (C/(b-a)) := by
  obtain ⟨D,hD,hd⟩ := exists_constant
  refine ⟨D^2*(2*Real.pi),fun a b h => ?_⟩
  have hp := sub_pos.mpr h
  obtain ⟨hi,hh⟩ := Cutoff.logPlateau_integral h.le
  obtain ⟨hr,hj⟩ := Cutoff.logRadial_integral hi
  refine of_bound (smooth h) (bounds a b) (hr.const_mul ((D/(b-a))^2)) (fun z => ?_) ?_
  · unfold rate Cutoff.logRadial
    by_cases hz : z = 0
    · subst z
      have he := inner h (z := 0) (by rw [norm_zero]; exact Real.exp_pos _)
      simp [he.fderiv_eq]
    rw [derivative h hz,div_pow]
    by_cases hc : Real.log ‖z‖ ∈ Icc a b
    · rw [Cutoff.logPlateau,indicator_of_mem hc,← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Cutoff.deriv_profile_nn h _) (hd _ _ h _) _) (sq_nonneg _)
    rw [Cutoff.deriv_profile_zero h hc,Cutoff.logPlateau,indicator_of_notMem hc]
    simp
  rw [integral_const_mul,hj,hh]
  apply le_of_eq
  field_simp

def innerStep (t : ℝ) (p z : ℂ) := step (-2*t) (-t) (z-p)
def outside (t : ℝ) (z : ℂ) := 1-step t (2*t) z

def all (P : Finset ℂ) (t : ℝ) (z : ℂ) := outside t z * ∏ p ∈ P, innerStep t p z

theorem all_cost (P : Finset ℂ) : ∃ C : ℝ, ∀ t : ℝ, 0 < t → Cost (all P t) (C/t) := by
  classical
  obtain ⟨A,hA⟩ := step_cost
  induction P using Finset.induction with
  | empty =>
    refine ⟨A,fun t ht => ?_⟩
    have hh := (hA t (2*t) (by linarith only [ht])).complement
    rw [show 2*t-t = t by ring] at hh
    rw [show all ∅ t = outside t from funext fun _ => by simp [all]]
    exact hh
  | @insert p P hp ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨2*(C+A),fun t ht => ?_⟩
    have hh := (hA (-2*t) (-t) (by linarith only [ht])).translate p
    rw [show -t-(-2*t) = t by ring] at hh
    have he : all (insert p P) t = fun z => all P t z * innerStep t p z := by
      funext z
      unfold all
      rw [Finset.prod_insert hp]
      ring
    rw [he,mul_div_assoc,add_div]
    exact (hC t ht).mul hh

end LogCutoff

end
end ZilberPink.Energy.Dirichlet
