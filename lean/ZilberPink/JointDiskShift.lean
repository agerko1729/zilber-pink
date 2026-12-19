import ZilberPink.MovingTestFamily

/-! # Branch independence in normalized logarithmic coordinates -/

namespace ZilberPink.Coordinates.WeightEstimate

open HodgeMinors Matrix NormedSpace Filter
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H : ℂ → Mat r} {N : Mat r}

theorem upper_of_exp {z : ℂ} (h : ‖Complex.exp (turn*z)‖ < 1) : 0 < z.im := by
  rw [Complex.norm_exp,Real.exp_lt_one_iff] at h
  simp [turn,Complex.mul_re,Complex.mul_im] at h
  nlinarith only [h,Real.pi_pos]

theorem periodic_upper {Y : Type} {F : ℂ → Y} (h : ∀ z : ℂ, 0 < z.im → F (z+1) = F z)
    {z t : ℂ} (hz : 0 < z.im) (he : Complex.exp (turn*z) = Complex.exp (turn*t)) : F z = F t := by
  let G := fun u : ℂ => if 0 < u.im then F u else F 0
  have hp : Function.Periodic G 1 := by
    intro u
    simp only [G,Complex.add_im,Complex.one_im,add_zero]
    split
    · exact h u ‹_›
    rfl
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hh : z = t + (n:ℂ) := by
    apply mul_left_cancel₀ turn_ne
    rw [mul_add,mul_comm turn (n:ℂ)]
    exact hn
  have ht : 0 < t.im := by simpa [hh] using hz
  have he' : G z = G t := by rw [hh]; simpa using hp.int_mul n t
  simpa only [G,if_pos hz,if_pos ht] using he'

theorem Shift.form (h : Shift w a Q H (exp N)) :
    (exp N).conjTranspose * formMatrix Q * exp N = formMatrix Q := by
  have he : (exp N).conjTranspose = (exp N).transpose := congrArg Matrix.transpose h.real
  rw [he]
  have hh := congrArg Matrix.transpose ((pairing_isometry_iff _ _ _).mp h.isometry)
  simpa only [formMatrix,transpose_mul,transpose_transpose,mul_assoc] using hh

theorem Shift.agree (h : Shift w a Q H (exp N)) {z t : ℂ} (hz : 0 < z.im)
    (he : Complex.exp (turn*z) = Complex.exp (turn*t)) :
    phase N (-z) * H z = phase N (-t) * H t ∧
      ∀ k (e : Rows r k), value w Q (level a e) (wedge e (H z)) = value w Q (level a e) (wedge e (H t)) := by
  constructor
  · refine periodic_upper (F := fun u => phase N (-u) * H u) ?_ hz he
    intro u hu
    dsimp only
    rw [h.shift u hu,← mul_assoc,show exp N = phase N 1 by simp [phase],← phase_add,show -(u+1)+1 = -u by ring]
  intro k e
  refine periodic_upper (F := fun u => value w Q (level a e) (wedge e (H u))) ?_ hz he
  intro u hu
  dsimp only
  rw [h.shift u hu,value_transport _ _ h.form]

theorem branch_parameter {x : ℂ} (hx : x ≠ 0) (hs : ‖x‖ < 1) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g x ∧ ∀ᶠ t in 𝓝 x, t ≠ 0 ∧ 0 < (g t).im ∧ Complex.exp (turn*g t) = t := by
  obtain ⟨f,hf,hf'⟩ := exists_logBranch hx hs
  refine ⟨fun t => turn⁻¹ * f t,analyticAt_const.fun_mul hf,?_⟩
  filter_upwards [hf',continuousAt_id.norm.eventually_lt continuousAt_const hs] with t ht ht'
  have he : Complex.exp (turn * (turn⁻¹ * f t)) = t := by rw [mul_inv_cancel_left₀ turn_ne,ht.2.2]
  exact ⟨ht.1,upper_of_exp (by rwa [he]),he⟩

end ZilberPink.Coordinates.WeightEstimate
