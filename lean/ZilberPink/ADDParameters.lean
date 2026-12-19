import ZilberPink.ACUSource

/-!
# A common parameter for commensurable logarithms

The coordinates are a common root parameter and the
difference of the logarithms after rescaling. The two disk
parameters are holomorphic in these variables, with locally
isolated joint fibers off the central divisor.
-/

namespace ZilberPink.Coordinates.LogPair

open HodgeMinors Filter Energy.Hermitian.EndCover
open scoped Topology

noncomputable section

variable {a b m n : ℕ} {r s : ℝ} {c : ℂ}

def left (b : ℕ) (u : ℂ × ℂ) := u.1 ^ b

def right (a : ℕ) (u : ℂ × ℂ) := u.1 ^ a * Complex.exp (turn * u.2)

theorem analytic_left (b : ℕ) (u : ℂ × ℂ) : AnalyticAt ℂ (left b) u := analyticAt_fst.pow b

theorem analytic_right (a : ℕ) (u : ℂ × ℂ) : AnalyticAt ℂ (right a) u :=
  (analyticAt_fst.pow a).fun_mul ((analyticAt_const.fun_mul analyticAt_snd).cexp)

theorem at_logarithm (u : ℂ × ℂ) (h : u.1 ≠ 0) (hc : c * b = a) :
    let z := (b:ℂ) * logCoord u.1
    Complex.exp (turn*z) = left b u ∧ Complex.exp (turn*(c*z + u.2)) = right a u := by
  intro z
  have he (m : ℕ) : Complex.exp (turn*((m:ℂ)*logCoord u.1)) = u.1 ^ m := by
    rw [mul_left_comm,Complex.exp_nat_mul,exp_turn_logCoord h]
  refine ⟨he b,?_⟩
  rw [show c*z = (a:ℂ)*logCoord u.1 by rw [← hc,mul_assoc],mul_add,Complex.exp_add,he]
  rfl

def root (b : ℕ) (t : ℂ) := Complex.exp ((turn * logCoord t) / b)

theorem root_pow (hb : 0 < b) {t : ℂ} (ht : t ≠ 0) : root b t ^ b = t := by
  rw [root,← Complex.exp_nat_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hb.ne'),exp_turn_logCoord ht]

theorem root_tendsto (hb : 0 < b) : Tendsto (root b) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 (pow_pos hε b))]
    with t ht hn
  rw [dist_zero_right]
  change dist t 0 < _ at hn
  rw [dist_zero_right,← root_pow hb ht,norm_pow] at hn
  exact lt_of_not_ge fun he => hn.not_ge (pow_le_pow_left₀ hε.le he b)

theorem right_root (hb : 0 < b) (hc : c * b = a) {t v : ℂ} (hv : v ≠ 0) :
    right a (root b t,logCoord v - c*logCoord t) = v := by
  rw [right,root,← Complex.exp_nat_mul,← Complex.exp_add]
  have he : (a:ℂ) * (turn * logCoord t / b) + turn * (logCoord v - c * logCoord t) =
      turn * logCoord v := by
    rw [← hc,mul_assoc,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hb.ne')]
    ring
  rw [he,exp_turn_logCoord hv]

theorem rational_ratio {c : ℚ} (hc : 0 < c) : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (c:ℂ) * b = a := by
  have hn : 0 < c.num := Rat.num_pos.mpr hc
  have he : c * (c.den : ℚ) = c.num := (eq_div_iff (Nat.cast_ne_zero.mpr c.pos.ne')).mp (Rat.num_div_den c).symm
  refine ⟨c.num.toNat,c.den,by omega,c.pos,?_⟩
  have h : (c:ℂ) * (c.den:ℂ) = c.num := by exact_mod_cast he
  rw [h]
  exact_mod_cast (Int.toNat_of_nonneg hn.le).symm

theorem isolates (hb : 0 < b) (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    {u : ℂ × ℂ} (hu : u.1 ≠ 0) :
    ∀ᶠ v in 𝓝 u, powerDisk 0 r m (left b v) = powerDisk 0 r m (left b u) →
      powerDisk 0 s n (right a v) = powerDisk 0 s n (right a u) → v = u := by
  have hf := (((((hasDerivAt_id u.1).pow b).pow m).const_mul ((r:ℂ)*Complex.I)).const_add 0)
  have hg := ((((((hasDerivAt_id u.2).const_mul turn).cexp.const_mul (u.1^a)).pow n).const_mul
    ((s:ℂ)*Complex.I)).const_add 0)
  have hf' := hf.eventually_ne (c := powerDisk 0 r m (left b u)) (by simp [hm.ne',hb.ne',hu,hr.ne'])
  have hg' := hg.eventually_ne (c := powerDisk 0 s n (right a u)) (by simp [hn.ne',hu,hs.ne',turn_ne])
  filter_upwards [(continuous_fst.tendsto u).eventually (eventually_nhdsWithin_iff.mp hf'),
    (continuous_snd.tendsto u).eventually (eventually_nhdsWithin_iff.mp hg')] with v hv hv' he he'
  have h₁ : v.1 = u.1 := not_ne_iff.mp fun hn => hv hn he
  have h₂ : v.2 = u.2 := by
    unfold right at he'
    rw [h₁] at he'
    exact not_ne_iff.mp fun hn => hv' hn he'
  exact Prod.ext h₁ h₂

end
end ZilberPink.Coordinates.LogPair
