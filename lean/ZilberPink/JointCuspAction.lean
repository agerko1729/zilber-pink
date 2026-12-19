import ZilberPink.JointDiskShift

/-! # Exponentiating commuting logarithms in several parameters -/

namespace ZilberPink.Coordinates.JointCusp

open Matrix NormedSpace Filter HodgeMinors
open scoped Matrix.Norms.Elementwise Topology

noncomputable section

variable {r k : ℕ} (N : Fin k → Mat r)

def generator (z : Vec k) := ∑ i, z i • N i

def action (z : Vec k) := exp (generator N z)

@[simp] theorem generator_single (i : Fin k) (t : ℂ) : generator N (Pi.single i t) = t • N i := by
  unfold generator
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ h
    rw [Pi.single_eq_of_ne h,zero_smul]
  · simp

@[simp] theorem action_single (i : Fin k) (t : ℂ) : action N (Pi.single i t) = phase (N i) t := by
  rw [action,generator_single,phase]

@[simp] theorem action_zero : action N 0 = 1 := by simp [action,generator]

theorem action_smul (c : ℂ) (z : Vec k) : action N (c • z) = phase (generator N z) c := by
  simp only [action,generator,Pi.smul_apply,smul_eq_mul,phase,Finset.smul_sum,smul_smul]

variable {N} (h : ∀ i j, Commute (N i) (N j))

include h

theorem action_add (z t : Vec k) : action N (z+t) = action N z * action N t := by
  have hc : Commute (generator N z) (generator N t) :=
    Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
      ((h i j).smul_left _).smul_right _
  unfold action
  rw [← Matrix.exp_add_of_commute _ _ hc]
  simp only [generator,Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem action_inv (z : Vec k) : (action N (-z))⁻¹ = action N z :=
  Matrix.inv_eq_right_inv (by rw [← action_add h,neg_add_cancel,action_zero])

theorem action_det (z : Vec k) : (action N z).det ≠ 0 := by
  have he : action N (-z) * action N z = 1 := by rw [← action_add h,neg_add_cancel,action_zero]
  exact right_ne_zero_of_mul_eq_one (by rw [← det_mul,he,det_one])

theorem action_insert {i : Fin k} {S : Finset (Fin k)} (hi : i ∉ S) (z : Vec k) :
    exp (∑ j ∈ insert i S, z j • N j) = phase (N i) (z i) * exp (∑ j ∈ S, z j • N j) := by
  rw [Finset.sum_insert hi,phase,Matrix.exp_add_of_commute]
  exact Commute.sum_right _ _ _ fun j _ => ((h i j).smul_left _).smul_right _

variable (hn : ∀ i, IsNilpotent (N i))
include hn

theorem nilpotent_generator (z : Vec k) : IsNilpotent (generator N z) :=
  Commute.isNilpotent_sum (f := fun i => z i • N i) (fun i _ => (hn i).smul (z i)) (fun i j _ _ => ((h i j).smul_left _).smul_right _)

theorem analytic_action (z : Vec k) : AnalyticAt ℂ (action N) z := by
  have ha (S : Finset (Fin k)) : AnalyticAt ℂ (fun t : Vec k => exp (∑ i ∈ S, t i • N i)) z := by
    induction S using Finset.induction with
    | empty => simpa only [Finset.sum_empty] using (analyticAt_const : AnalyticAt ℂ (fun _ : Vec k => exp (0:Mat r)) z)
    | @insert i S hi ih =>
      have hc : AnalyticAt ℂ (fun t : Vec k => t i) z := analyticAt_pi_iff.mp analyticAt_id i
      have hg := (phase_analytic (hn i) (z i)).comp_of_eq hc rfl
      simp_rw [action_insert h hi]
      refine analyticAt_pi_iff.mpr fun u => analyticAt_pi_iff.mpr fun v => ?_
      simp_rw [mul_apply]
      exact Finset.analyticAt_fun_sum Finset.univ fun l _ =>
        (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hg u) l).fun_mul (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ih l) v)
  exact ha Finset.univ

end
end ZilberPink.Coordinates.JointCusp
