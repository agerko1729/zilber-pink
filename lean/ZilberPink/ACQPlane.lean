import ZilberPink.ACQLog
import ZilberPink.ACHApproach
import ZilberPink.RealLieArc

/-!
# The normalized horizontal lift and all logarithmic branches
-/

namespace ZilberPink.Coordinates.HodgeMinors

open Matrix NormedSpace Filter Energy.Hermitian.EndCover
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {H : ℂ → Mat r} {N : Mat r} {k : ℝ} {m : ℕ}

theorem exp_turn_logCoord {t : ℂ} (ht : t ≠ 0) : Complex.exp (turn * logCoord t) = t := by
  rw [logCoord,mul_inv_cancel_left₀ turn_ne,Complex.exp_log ht]

theorem logCoord_re (t : ℂ) : |(logCoord t).re| ≤ 1 := by
  have he := congrArg Complex.im (show turn * logCoord t = Complex.log t from mul_inv_cancel_left₀ turn_ne _)
  simp [turn,Complex.mul_im,Complex.mul_re,Complex.log_im] at he
  have hb := Complex.abs_arg_le_pi t
  rw [← he,abs_mul,abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hb
  nlinarith only [hb,Real.pi_pos]

theorem logCoord_im : Tendsto (fun t => (logCoord t).im) (𝓝[≠] (0:ℂ)) atTop := by
  refine (LogPolynomial.Growth.of_upper_halfplane (l := 𝓝[≠] (0:ℂ)) (t := id) (z := logCoord)
    (show 0 < 2 * Real.pi by positivity) nhdsWithin_le_nhds ?_ (Eventually.of_forall logCoord_re)).2
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat,turn,id] using exp_turn_logCoord ht

def normalized (H : ℂ → Mat r) (k : ℝ) (m : ℕ) (z : ℂ) := H (logParameter k m (turn * z))

theorem normalized_logCoord (H : ℂ → Mat r) (k : ℝ) (m : ℕ) (t : ℂ) :
    normalized H k m (logCoord t) = diskFrame H k m t := by
  rw [normalized,logCoord,mul_inv_cancel_left₀ turn_ne]
  rfl

theorem Halfplane.normalized_shift (h : Halfplane w a Q H k m N) (hr : N.map (starRingEnd ℂ) = N) :
    WeightEstimate.Shift w a Q (normalized H k m) (exp (-N)) := by
  have hu (z : ℂ) (hz : 0 < z.im) : logParameter k m (turn * z) ∈ upper := by
    apply logParameter_mem h.pos m
    rw [Complex.norm_exp,Real.exp_le_one_iff]
    simp [turn,Complex.mul_re,Complex.mul_im]
    positivity
  have hi : exp (-N) * exp N = 1 := by simpa [phase] using phase_neg_mul N 1
  have hi' : exp N * exp (-N) = 1 := by simpa [phase] using phase_neg_mul N (-1)
  have hr' : (exp N).map (starRingEnd ℂ) = exp N := by
    simpa only [expFlow,one_smul] using expFlow_real hr 1
  have hr'' : (exp (-N)).map (starRingEnd ℂ) = exp (-N) := by
    simpa only [expFlow,neg_one_smul] using expFlow_real hr (-1)
  refine ⟨fun z hz => horizontal_comp (h.horizontal _ (hu z hz))
    ((analytic_logParameter ..).comp (analyticAt_const.fun_mul analyticAt_id)),fun z hz => ?_,hr'',?_⟩
  · unfold normalized
    rw [mul_add,mul_one,show logParameter k m (turn * z + turn) = _ from logParameter_translate ..,
      ← h.shift _ (hu z hz),← mul_assoc,hi,one_mul]
  have he : (exp N).conjTranspose = (exp N).transpose := congrArg Matrix.transpose hr'
  have hs := congrArg Matrix.transpose h.isometry
  rw [he] at hs
  have hp : ∀ u v, pairing Q ((exp N).mulVec u) ((exp N).mulVec v) = pairing Q u v := by
    apply (pairing_isometry_iff _ _ _).mpr
    simpa only [formMatrix,transpose_mul,transpose_transpose,mul_assoc] using hs
  intro u v
  rw [← hp ((exp (-N)).mulVec u),mulVec_mulVec,mulVec_mulVec,hi',one_mulVec,one_mulVec]

theorem Halfplane.every_branch (h : Halfplane w a Q H k m N)
    {t z : ℂ} (ht : t ≠ 0) (ht' : ‖t‖ ≤ 1) (he : Complex.exp (turn * z) = t) :
    phase N z * normalized H k m z = phase N (logCoord t) * diskFrame H k m t := by
  have hh : ∀ x, ‖Complex.exp x‖ ≤ 1 →
      phase N (turn⁻¹ * (x+turn)) * H (logParameter k m (x+turn)) =
        phase N (turn⁻¹*x) * H (logParameter k m x) := by
    intro x hx
    rw [mul_add,inv_mul_cancel₀ turn_ne,phase_add,show phase N 1 = exp N by simp [phase],
      show logParameter k m (x+turn) = _ from logParameter_translate ..,mul_assoc,
      h.shift _ (logParameter_mem h.pos m hx)]
  have hs := periodic_of_exp (F := fun x => phase N (turn⁻¹*x) * H (logParameter k m x))
    hh (he.symm ▸ ht') (he.trans (Complex.exp_log ht).symm)
  simpa only [inv_mul_cancel_left₀ turn_ne,normalized,logCoord,diskFrame,Function.comp_apply] using hs

end
end ZilberPink.Coordinates.HodgeMinors
