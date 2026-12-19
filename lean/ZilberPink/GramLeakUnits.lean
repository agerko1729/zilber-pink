import ZilberPink.GramLeakCalibration

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover FrameTaylor Matrix
variable {P : Finset ℂ} {n : ℕ} {M : Model P n}
    {G : Type} [Group G] {D : ArithmeticFrame.Deck M G} {h : M.IsArithmetic}
    (A : ArithmeticFrame.Frame D h) {I : Type} [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
    (x y : M.Ω) (d l : ℕ)

/-- Conversion in the units of the transport comparison. J is
an upper bound on the squared-scale meromorphic leak per register. -/
theorem raw_units [Nonempty I] (X Y : Frame I) {R : ℝ} {s t : ℂ}
    (hR : 1 ≤ R) (hs : s ≠ 0) (ht : t ≠ 0) (hs' : ‖s⁻¹‖ ≤ R) (ht' : ‖t⁻¹‖ ≤ R)
    (hp : (M.π y).val ≠ (M.π x).val) (hq : ‖(M.π y).val-(M.π x).val‖ ≤ R)
    (hd : 0 < d) (m : ℕ) (hm : 0 < m)
    {a J : ℝ} (ha : 0 < a)
    (hJ : a^2 * leak (circle A ρ x y d (m*d) s t) (copies d X) (copies (m*d) Y) ≤ Fintype.card I * J) :
    a * leak (A.cauchyTransport ρ x y d (m*d)) (copies d X) (copies d Y) / ((d:ℝ)*Fintype.card I) ≤
      J/(a*d) + (12*(m:ℝ)^2*Real.log (4*R))*(a*d) := by
  have hc : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hh : (1:ℝ) ≤ (m*d:ℕ) := by exact_mod_cast Nat.mul_pos hm hd
  have hlog : 0 ≤ Real.log (4*R) := Real.log_nonneg (by linarith)
  have hr : Real.log 2 / 2 ≤ (m*d:ℕ)*Real.log (4*R) := calc
    _ ≤ Real.log (4*R) := by
      have h := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ 4*R)
      linarith
    _ ≤ _ := le_mul_of_one_le_left hlog hh
  have hA : allowance I R (m*d) ≤ 3 * (m:ℝ)^2 * (d:ℝ)^2 * Fintype.card I * Real.log (4*R) := by
    unfold allowance
    simp only [Modes,Fintype.card_prod,Fintype.card_fin]
    calc
      _ ≤ (m*d*Fintype.card I:ℕ)*((2*(m*d):ℕ)*Real.log (4*R)+(m*d:ℕ)*Real.log (4*R)) := by gcongr
      _ = _ := by push_cast;ring
  have hl := calibration A ρ x y d (m*d) hR hs ht hs' ht' hp hq (Nat.le_mul_of_pos_left d hm) X Y
  have hC := (le_div_iff₀ (sq_pos_of_pos ha)).mpr ((mul_comm _ (a^2)).trans_le hJ)
  apply (div_le_iff₀ (mul_pos hd' hc)).mpr
  calc
    _ ≤ a * (Fintype.card I * J / a^2 + 4 * (3 * (m:ℝ)^2 * (d:ℝ)^2 * Fintype.card I * Real.log (4*R))) :=
      mul_le_mul_of_nonneg_left (hl.trans (add_le_add hC (mul_le_mul_of_nonneg_left hA (by norm_num)))) ha.le
    _ = _ := by field_simp;ring

/-- Choosing the number of modes so that a*d is comparable
with η*u, where u is the square root of the thermal rank. -/
theorem normalized {L J a d k u c ε η : ℝ}
    (hk : 0 < k) (hu : 0 < u) (hc : 0 ≤ c) (hε : 0 ≤ ε) (hη : 0 < η)
    (hm : η*u ≤ a*d) (hm' : a*d ≤ 2*η*u) (hJ : J ≤ ε*k*u^2)
    (hL : L ≤ J/(a*d) + c*k*(a*d)) : L/(k*u) ≤ ε/η + 2*c*η := by
  have hj : J/(a*d) ≤ (ε*k*u^2)/(η*u) := by gcongr
  apply (div_le_iff₀ (mul_pos hk hu)).mpr
  calc
    _ ≤ (ε*k*u^2)/(η*u) + c*k*(2*η*u) :=
      hL.trans (add_le_add hj (mul_le_mul_of_nonneg_left hm' (mul_nonneg hc hk.le)))
    _ = _ := by field_simp

end
end ZilberPink.GramLeak
