import ZilberPink.JointCuspPencils
import ZilberPink.LiftWallExtend

/-!
# A single-valued pencil at a trivial-monodromy wall
-/

namespace ZilberPink.Coordinates

open Set Function Filter ComplexGerms WeightEstimate PuncturedLine HorizontalExtension
open scoped Matrix.Norms.Elementwise Topology
noncomputable section

variable {d r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

namespace JointCusp

open HodgeMinors HalfplaneProduct
variable {H : Vec (d+1) × Vec 0 → Mat r} {T : Fin (d+1) → Mat r}

namespace Wall

theorem cons_upper {z : Vec d} (hz : z ∈ upper d) {s : ℂ} (hs : 0 < s.im) :
    (Fin.cons s z, (0 : Vec 0)) ∈ region (d+1) 0 :=
  ⟨Fin.cases hs hz,Metric.mem_ball_self zero_lt_one⟩

theorem cons_shift_head (s : ℂ) (z : Vec d) :
    Fin.cons (s+1) z = (Fin.cons s z : Vec (d+1)) + Pi.single 0 1 := by
  apply funext
  rw [Fin.forall_fin_succ]
  simp

theorem cons_shift_tail (s : ℂ) (z : Vec d) (i : Fin d) :
    Fin.cons s (z + Pi.single i 1) = (Fin.cons s z : Vec (d+1)) + Pi.single i.succ 1 := by
  apply funext
  rw [Fin.forall_fin_succ]
  simp [Pi.single_apply,Ne.symm (Fin.succ_ne_zero i)]

theorem analytic_cons {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {t : E}
    {f : E → ℂ} {g : E → Vec d} (hf : AnalyticAt ℂ f t) (hg : AnalyticAt ℂ g t) :
    AnalyticAt ℂ (fun t => (Fin.cons (f t) (g t) : Vec (d+1))) t := by
  apply analyticAt_pi_iff.mpr
  rw [Fin.forall_fin_succ]
  exact ⟨hf,analyticAt_pi_iff.mp hg⟩

def domain (d : ℕ) : Set (Vec (d+1)) := {x | ‖x 0‖ < 1 ∧ Fin.tail x ∈ upper d}

theorem open_domain : IsOpen (domain d) := by
  have ht : Continuous (Fin.tail : Vec (d+1) → Vec d) := continuous_pi fun i => continuous_apply i.succ
  exact (isOpen_lt (continuous_apply 0).norm continuous_const).inter ((isOpen_upper _).preimage ht)

def localFrame (H : Vec (d+1) × Vec 0 → Mat r) (x : Vec (d+1)) :=
  H (Fin.cons (logCoord (x 0)) (Fin.tail x),0)

end Wall

open Wall

theorem Pencils.agree_head (h : Pencils w a Q H T) (h₀ : T 0 = 1) {z : Vec d} (hz : z ∈ upper d)
    {s t : ℂ} (hs : 0 < s.im) (he : Complex.exp (turn*s) = Complex.exp (turn*t)) :
    H (Fin.cons s z,0) = H (Fin.cons t z,0) := by
  apply periodic_upper (F := fun u => H (Fin.cons u z,0)) _ hs he
  intro u hu
  change H (Fin.cons (u+1) z,0) = H (Fin.cons u z,0)
  rw [cons_shift_head,h.shift _ (cons_upper hz hu) 0,h₀,one_mul]

theorem Pencils.marked_head (h : Pencils w a Q H T) (h₀ : T 0 = 1)
    {x : Vec (d+1)} (hx : x ∈ domain d) (hn : x 0 ≠ 0) : MarkedSource w a Q (localFrame H) x := by
  obtain ⟨f,hf,he⟩ := exists_logBranch hn hx.1
  let g := fun t : Vec (d+1) => turn⁻¹ * f (t 0)
  let q : Vec (d+1) → Vec (d+1) × Vec 0 := fun t => (Fin.cons (g t) (Fin.tail t),0)
  have hfst : AnalyticAt ℂ (fun t : Vec (d+1) => t 0) x := analyticAt_pi_iff.mp analyticAt_id _
  have htail : AnalyticAt ℂ (Fin.tail : Vec (d+1) → Vec d) x :=
    analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp analyticAt_id i.succ
  have hg : AnalyticAt ℂ g x := analyticAt_const.fun_mul (hf.comp_of_eq hfst rfl)
  have hq : AnalyticAt ℂ q x := (analytic_cons hg htail).prod analyticAt_const
  have hu : ∀ᶠ t in 𝓝 x, q t ∈ region (d+1) 0 ∧ H (q t) = localFrame H t := by
    filter_upwards [open_domain.mem_nhds hx,hfst.continuousAt.eventually he] with t ht he
    have hp : Complex.exp (turn*g t) = t 0 := by
      rw [show turn*g t = f (t 0) from mul_inv_cancel_left₀ turn_ne _]
      exact he.2.2
    have hz : 0 < (g t).im := upper_of_exp (by rw [hp];exact ht.1)
    exact ⟨cons_upper ht.2 hz,h.agree_head h₀ ht.2 hz (hp.trans (exp_turn_logCoord he.1).symm)⟩
  exact ((h.marked _ hu.self_of_nhds.1).comp hq).of_eventuallyEq (hu.mono fun _ h => h.2)

end JointCusp
end
end ZilberPink.Coordinates
