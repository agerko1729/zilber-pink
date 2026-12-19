import ZilberPink.CuspEquationsData
import ZilberPink.BranchSource

/-! # Local parameters after taking powers and lifting to logarithmic coordinates -/

namespace ZilberPink.Coordinates.JointCusp.BranchProbe

open HodgeMinors Filter Set
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {k d c r : ℕ} (m : Fin k → ℕ)

abbrev Space (k d : ℕ) := Vec k × Vec d

abbrev Parameters (k d : ℕ) := Vec (Module.finrank ℂ (Space k d))

def split (k d : ℕ) : Parameters k d ≃L[ℂ] Space k d :=
  (Module.finBasis ℂ _).equivFun.toContinuousLinearEquiv.symm

def raise (x : Space k d) := (power m x.1,x.2)

def move (x : Space k d) (t : Parameters k d) := (x.1 * down ((split k d t).1),x.2 + (split k d t).2)

theorem analytic_raise (x : Space k d) : AnalyticAt ℂ (raise m) x :=
  (analyticAt_pi_iff.mpr fun i => (analyticAt_pi_iff.mp analyticAt_fst i).pow (m i)).prod analyticAt_snd

theorem raise_zero (hm : ∀ i, 0 < m i) : raise (d := d) m 0 = 0 := by
  refine Prod.ext (funext fun i => zero_pow (hm i).ne') rfl

theorem divisor_raise (hm : ∀ i, 0 < m i) (x : Space k d) : divisor (raise m x) ≠ 0 ↔ divisor x ≠ 0 := by
  rw [divisor_ne,divisor_ne]
  refine forall_congr' fun i => ?_
  exact ⟨fun hn he => hn (by simp [raise,power,he,(hm i).ne']),pow_ne_zero _⟩

theorem move_zero (x : Space k d) : move x 0 = x := by
  have he : down (0 : Vec k) = 1 := by ext; simp [down]
  simp [move,he]

theorem move_eq (x : Space k d) {z : Vec k} (hz : down z = x.1) (t : Parameters k d) :
    move x t = (down (z + (split k d t).1),x.2 + (split k d t).2) := by
  unfold move
  rw [← hz]
  refine Prod.ext ?_ rfl
  funext i
  simp only [down,Pi.mul_apply,Pi.add_apply,mul_add,Complex.exp_add]

theorem analytic_move {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}
    {A : E → Space k d} {B : E → Parameters k d} (ha : AnalyticAt ℂ A x) (hb : AnalyticAt ℂ B x) :
    AnalyticAt ℂ (fun t => move (A t) (B t)) x := by
  have ht := ((split k d).analyticAt _).comp hb
  exact ((analyticAt_fst.comp ha).fun_mul ((analytic_down _).comp (analyticAt_fst.comp ht))).prod
    ((analyticAt_snd.comp ha).add (analyticAt_snd.comp ht))

theorem exists_local_section (hm : ∀ i, 0 < m i) (x : Space k d) (hx : divisor x ≠ 0) :
    ∃ q : Space k d → Parameters k d, AnalyticAt ℂ q (raise m x) ∧ q (raise m x) = 0 ∧
      (raise m ∘ move x) ∘ q =ᶠ[𝓝 (raise m x)] id := by
  let y := raise m x
  have hy := (divisor_ne.mp ((divisor_raise m hm x).mpr hx))
  let H := fun (v : Space k d) => (fun i => logCoord (v.1 i / y.1 i) / (m i : ℂ),v.2 - x.2)
  have hH : AnalyticAt ℂ H y := by
    refine (analyticAt_pi_iff.mpr fun i => ?_).prod (analyticAt_snd.sub analyticAt_const)
    have ha : AnalyticAt ℂ (fun v : Space k d => v.1 i / y.1 i) y := (analyticAt_pi_iff.mp analyticAt_fst i).div_const
    exact (analyticAt_const.fun_mul (ha.clog (by rw [div_self (hy i)];exact Complex.one_mem_slitPlane))).div_const
  have h₀ : H y = 0 := by
    refine Prod.ext (funext fun i => ?_) (sub_self x.2)
    change logCoord (y.1 i / y.1 i) / (m i : ℂ) = 0
    rw [div_self (hy i),logCoord,Complex.log_one,mul_zero,zero_div]
  refine ⟨(split k d).symm ∘ H,((split k d).symm.analyticAt _).comp hH,by rw [Function.comp_apply,h₀,map_zero],?_⟩
  filter_upwards [(analytic_divisor y).continuousAt.eventually_ne ((divisor_raise m hm x).mpr hx)] with t ht
  simp only [Function.comp_apply,id_eq,move,ContinuousLinearEquiv.apply_symm_apply]
  refine Prod.ext (funext fun i => ?_) (by simp [raise,H])
  change (x.1 i * Complex.exp (turn * (logCoord (t.1 i / y.1 i) / (m i : ℂ)))) ^ m i = t.1 i
  have hi : (m i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hm i).ne'
  have he : (m i : ℂ) * (turn * (logCoord (t.1 i / y.1 i) / (m i : ℂ))) = turn * logCoord (t.1 i / y.1 i) := by
    rw [mul_left_comm,mul_div_cancel₀ _ hi]
  rw [mul_pow,← Complex.exp_nat_mul,he,exp_turn_logCoord (div_ne_zero (divisor_ne.mp ht i) (hy i))]
  exact mul_div_cancel₀ _ (hy i)

end
end ZilberPink.Coordinates.JointCusp.BranchProbe
