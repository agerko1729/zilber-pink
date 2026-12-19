import ZilberPink.ACVGrades
import ZilberPink.ACQDisk

/-! # Real rescaling on the vertical axis -/

namespace ZilberPink.Coordinates.WeightEstimate

open Filter HodgeMinors NormedSpace Matrix
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

def radius (n : ℕ) : ℝ := n + 1

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem radius_ne (n : ℕ) : (radius n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (radius_pos n).ne'

theorem radius_large : Tendsto radius atTop atTop :=
  tendsto_atTop_mono (fun _ : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

def height (n : ℕ) := radius n ^ 2

def vertical (n : ℕ) := (height n:ℂ) * Complex.I

def axis (n : ℕ) := Complex.exp (turn * vertical n)

theorem height_large : Tendsto height atTop atTop :=
  tendsto_atTop_mono (fun n => by
    have h : 1 ≤ radius n := le_add_of_nonneg_left (Nat.cast_nonneg n)
    change radius n ≤ radius n ^ 2
    nlinarith only [h]) radius_large

@[simp] theorem vertical_re (n : ℕ) : (vertical n).re = 0 := by simp [vertical]

@[simp] theorem vertical_im (n : ℕ) : (vertical n).im = height n := by simp [vertical]

theorem axis_zero : Tendsto axis atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_zero_iff_norm_tendsto_zero.mpr ?_,
    Eventually.of_forall fun n => Complex.exp_ne_zero _⟩
  have hm := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (height_large.const_mul_atTop (by positivity : 0 < 2 * Real.pi)))
  simpa [Function.comp_def,axis,Complex.norm_exp,turn,Complex.mul_re,Complex.mul_im] using hm

namespace Chains

variable {r : ℕ} {N : Mat r} (D : Chains N) (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N)

def change (n : ℕ) : RationalChange r where
  l := D.dilation (radius n)
  v := D.dilation (radius n:ℂ)⁻¹
  lv := D.dilation_inv _ (radius_ne n)
  vl := by simpa only [inv_inv] using D.dilation_inv _ (inv_ne_zero (radius_ne n))
  l_rat i j := rational_of_fixed fun σ => congrArg (fun M : Mat r => M i j) (D.graded_fixed (hr σ)
    (f := fun k => (radius n:ℂ)^k) (fun _ => by simp [radius]))
  v_rat i j := rational_of_fixed fun σ => congrArg (fun M : Mat r => M i j) (D.graded_fixed (hr σ)
    (f := fun k => ((radius n:ℂ)⁻¹)^k) (fun _ => by simp [radius]))

theorem change_normSq (n : ℕ) (u : Vec r) :
    D.normSq 1 ((D.change hr n).l.mulVec u) = D.normSq (height n) u := by
  unfold normSq
  refine Finset.sum_congr rfl fun s _ => ?_
  change 1 ^ D.grade s * ‖D.B.coord s ((D.dilation _).mulVec u)‖^2 = _
  rw [dilation,D.graded_coord,_root_.one_zpow,one_mul,norm_mul,mul_pow,norm_zpow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (radius_pos _),height]
  congr 1
  rw [pow_two,pow_two,mul_zpow]

theorem change_flow (hn : IsNilpotent N) (n : ℕ) :
    (D.change hr n).l * phase N (vertical n) = phase N Complex.I * (D.change hr n).l := by
  let A := (D.change hr n).l
  have he : SemiconjBy A (vertical n • N) (Complex.I • N) := by
    change D.dilation _ * (vertical n • N) = (Complex.I • N) * D.dilation _
    rw [vertical,height,Complex.ofReal_pow,mul_comm,← smul_smul,mul_smul_comm,D.dilation_comm _ (radius_ne n),
      smul_mul_assoc]
  obtain ⟨m,hm⟩ := hn
  have hp (z : ℂ) : phase N z = ∑ j ∈ Finset.range m, (j.factorial:ℂ)⁻¹ • (z • N)^j := by
    rw [phase,exp_eq_tsum ℂ]
    apply tsum_eq_sum
    intro j hj
    rw [smul_pow,pow_eq_zero_of_le (le_of_not_gt (mt Finset.mem_range.mpr hj)) hm,smul_zero,smul_zero]
  change A * _ = _ * A
  rw [hp,hp,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm,smul_mul_assoc,(he.pow_right j).eq]

end Chains
end
end ZilberPink.Coordinates.WeightEstimate
