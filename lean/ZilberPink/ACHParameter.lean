import ZilberPink.ACHModerate
import ZilberPink.ACDUpper
import ZilberPink.ACBPower
import ZilberPink.LocalLattice

/-!
# Logarithmic parameter on a ramified punctured disk
-/

namespace ZilberPink.Coordinates.HodgeMinors

open Filter PuncturedLine Energy.Hermitian.EndCover
open scoped Topology

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {H : ℂ → Mat r} {g : ℂ → ℂ} {x : ℂ}

theorem horizontal_comp (h : HorizontalAt w a Q H (g x)) (hg : AnalyticAt ℂ g x) :
    HorizontalAt w a Q (H ∘ g) x := by
  obtain ⟨hp,F,hF⟩ := h
  let s := offset (g x) ∘ g ∘ center x
  have hs : AnalyticAt ℂ s 0 := (analytic_offset (g x)).comp_of_eq
    (hg.comp_of_eq (analytic_center x) (center_zero x)) (by simp)
  refine ⟨hp,F ∘ s,hF.of_factorization hs (by simp [s]) ?_⟩
  exact Eventually.of_forall fun t => by simp [s]

def turn : ℂ := 2 * (Real.pi:ℂ) * Complex.I

theorem turn_ne : turn ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
  (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

def logCoord (t : ℂ) := turn⁻¹ * Complex.log t

theorem logCoord_growth {α : Type} {l : Filter α} {t : α → ℂ} (ht : Tendsto t l (𝓝 0))
    (hn : ∀ᶠ x in l, t x ≠ 0) :
    LogPolynomial.Growth l t (logCoord ∘ t) :=
  (LogPolynomial.Growth.log ht hn).scale (inv_ne_zero turn_ne)

theorem analytic_logParameter (k : ℝ) (m : ℕ) (z : ℂ) : AnalyticAt ℂ (logParameter k m) z :=
  analyticAt_const.sub ((analyticAt_const.fun_mul analyticAt_id).fun_mul analyticAt_const)

theorem logParameter_height {k : ℝ} (hk : 0 < k) (m : ℕ) {z : ℂ} (h : ‖Complex.exp z‖ ≤ 1) :
    1 ≤ (logParameter k m z).im := by
  have hz : z.re ≤ 0 := by simpa [Complex.norm_exp] using h
  have he := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (m:ℝ)/k by positivity) hz
  simp only [logParameter,Complex.sub_im,Complex.I_im,Complex.mul_im,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re,Complex.I_re,mul_one,mul_zero,zero_mul,add_zero,sub_zero]
  linarith only [he]

theorem logParameter_norm (k : ℝ) (m : ℕ) (t : ℂ) :
    1+‖logParameter k m (Complex.log t)‖ ≤ (2 + |(m:ℝ)/k| * ‖turn‖) * (1+‖logCoord t‖) := by
  have hc : Complex.log t = turn * logCoord t := (mul_inv_cancel_left₀ turn_ne _).symm
  have hh := norm_sub_le Complex.I (((↑((m:ℝ)/k):ℂ) * Complex.log t) * Complex.I)
  change ‖logParameter k m (Complex.log t)‖ ≤ _ at hh
  have hl := congrArg norm hc
  rw [norm_mul] at hl
  simp only [norm_mul,hl,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at hh
  nlinarith only [hh,norm_nonneg (logCoord t),mul_nonneg (abs_nonneg ((m:ℝ)/k)) (norm_nonneg turn)]

theorem periodic_of_exp {Y : Type*} {F : ℂ → Y}
    (h : ∀ z, ‖Complex.exp z‖ ≤ 1 → F (z+turn) = F z)
    {z v : ℂ} (hz : ‖Complex.exp z‖ ≤ 1) (he : Complex.exp z = Complex.exp v) : F z = F v := by
  classical
  let G := fun t => if ‖Complex.exp t‖ ≤ 1 then F t else F 0
  have hp : Function.Periodic G turn := by
    intro t
    simp only [G,Complex.exp_add,show Complex.exp turn = 1 from Complex.exp_two_pi_mul_I,mul_one]
    split
    · exact h t ‹_›
    rfl
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hh : G z = G v := by rw [hn]; exact hp.int_mul n v
  simpa only [G,if_pos hz,if_pos (he ▸ hz)] using hh

theorem exists_logBranch (hx : x ≠ 0) (hs : ‖x‖ < 1) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g x ∧ ∀ᶠ t in 𝓝 x, t ≠ 0 ∧ ‖t‖ ≤ 1 ∧ Complex.exp (g t) = t := by
  let g := fun t : ℂ => Complex.log (t/x) + Complex.log x
  have hg : AnalyticAt ℂ g x :=
    ((analyticAt_clog Complex.one_mem_slitPlane).comp_of_eq (analyticAt_id.div analyticAt_const hx)
      (div_self hx)).add analyticAt_const
  refine ⟨g,hg,?_⟩
  filter_upwards [eventually_ne_nhds hx,continuousAt_id.norm.eventually_lt continuousAt_const hs] with t ht hh
  refine ⟨ht,hh.le,?_⟩
  rw [show g t = _ + _ from rfl,Complex.exp_add,Complex.exp_log (div_ne_zero ht hx),Complex.exp_log hx,div_mul_cancel₀ _ hx]

end
end ZilberPink.Coordinates.HodgeMinors
