import ZilberPink.GramLeakComposition

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix
open scoped ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]

@[simp] theorem mass_neg (T : Matrix I I ℂ) : mass (-T) = mass T := by
  simp [mass]

@[simp] theorem logVol_neg (T : Matrix I I ℂ) : logVol (-T) = logVol T := by
  simp [logVol]

/-- The loss caused by adding an identity is at most a constant
times the output dimension. -/
theorem mass_shift (T : Matrix I I ℂ) : mass (1+T) ≤ 3^Fintype.card I * mass T := by
  have h : ((3:ℂ) • (1+T*Tᴴ) - (1+(1+T)*(1+T)ᴴ)).PosSemidef := by
    rw [show (3:ℂ) • (1+T*Tᴴ) - (1+(1+T)*(1+T)ᴴ) = (1-T)*(1-T)ᴴ + T*Tᴴ by
      rw [show (3:ℂ) = 1+1+1 by norm_num,add_smul,add_smul,one_smul,conjTranspose_sub,conjTranspose_add,conjTranspose_one]
      noncomm_ring]
    exact (posSemidef_self_mul_conjTranspose _).add (posSemidef_self_mul_conjTranspose _)
  calc
    _ ≤ ‖((3:ℂ) • (1+T*Tᴴ)).det‖ := det_mono (PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose _)) h
    _ = _ := by rw [det_smul,norm_mul,norm_pow]; norm_num [mass]

def slack (I : Type) [Fintype I] : ℝ := Fintype.card I * Real.log 3 / 2

theorem slack_nonneg (J : Type) [Fintype J] : 0 ≤ slack J := by
  unfold slack
  positivity

theorem logVol_shift (T : Matrix I I ℂ) : logVol (1+T) ≤ slack I + logVol T := by
  have h := Real.log_le_log (mass_pos _) (mass_shift T)
  rw [Real.log_mul (by positivity) (mass_pos T).ne',Real.log_pow] at h
  unfold slack logVol
  linarith

theorem logVol_one : logVol (1 : Matrix I I ℂ) ≤ slack I := by
  have h := logVol_shift (0 : Matrix I I ℂ)
  simpa [logVol,mass] using h

end
end ZilberPink.GramLeak
